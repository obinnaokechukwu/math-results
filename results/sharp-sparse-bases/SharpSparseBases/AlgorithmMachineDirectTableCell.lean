module
public import SharpSparseBases.AlgorithmMachineDirectCellWire
public import SharpSparseBases.AlgorithmMachineTwoTableSource
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectTableCell
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
inductive Bank | row (b:TwoTableRead.Bank) | lookup (b:UnaryRecordLookup.Bank) | cell (b:DirectCellWire.Bank) | saved | reversed
deriving DecidableEq,Repr,Fintype
inductive Phase | copy (p:CopyWord.Phase) | row (p:TwoTableRead.Phase) | lookup (p:UnaryRecordLookup.Phase)
 | cell (p:DirectCellWire.Phase) | clear (y:Bool) | done deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Store:=Bank→List Bool
def rowRank:Bank:=.cell (.field .x)
def rowCount:Bank:=.cell (.field .rows)
def target:Bank:=.lookup .index
def table:Bank:=.row (.packet .source)
def selectedRow:Bank:=.row (.packet .first)
def selectedY:Bank:=.cell (.field .y)
def outputKey:Bank:=.cell .out
def copySlot:CopyWord.Bank→Bank
 | .source=>rowRank | .saved=>.saved | .reverseCopy=>.reversed | .forwardCopy=>.row .index
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
 ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def rowLayout:Layout TwoTableRead.Alphabet Alphabet:=⟨⟨Bank.row,fun _ _ h=>Bank.row.inj h⟩,fun _=>Equiv.refl Bool⟩
def lookupSlot:UnaryRecordLookup.Bank→Bank
 | .stream=>selectedRow | .out=>selectedY | j=>.lookup j
def lookupLayout:Layout UnaryRecordLookup.Alphabet Alphabet:=
 ⟨⟨lookupSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def cellLayout:Layout DirectCellWire.Alphabet Alphabet:=⟨⟨Bank.cell,fun _ _ h=>Bank.cell.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.row .next) (CopyWord.machine p)
 | .row p=>relocate rowLayout Phase.row (fun _=>.lookup .skip) (TwoTableRead.machine p)
 | .lookup p=>relocate lookupLayout Phase.lookup (fun _=>.cell .endCell) (UnaryRecordLookup.machine p)
 | .cell p=>relocate cellLayout Phase.cell (fun _=>.clear false) (DirectCellWire.machine p)
 | .clear y=>.pop (if y then selectedY else selectedRow) (fun _ b=>b)
    (.branch Option.isSome (.goto fun _=>.clear y) (.goto fun _=>if y then .done else .clear true))
 | .done=>.load (fun _=>none) .halt
def owners (tab:List Bool) (x a R:ℕ) (out:List Bool):Store
 | .row (.packet .source)=>tab
 | .lookup .index=>List.replicate a false
 | .cell (.field .x)=>List.replicate x false
 | .cell (.field .rows)=>List.replicate R true
 | .cell .out=>out
 | _=>[]
def cfg (p:Option Phase) (v:Register) (s:Store):Cfg:=⟨p,v,s⟩
def input (tab:List Bool) (x a R:ℕ) (out:List Bool):Cfg:=cfg (some (.copy (.read false))) none (owners tab x a R out)
def output (tab:List Bool) (x a R:ℕ) (out:List Bool):Cfg:=cfg none none (owners tab x a R out)
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
 cases p with
 | copy p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
 | row p=>rw [machine,relocate_calls];exact TwoTableRead.stack_calls p
 | lookup p=>rw [machine,relocate_calls];exact UnaryRecordLookup.stack_calls p
 | cell p=>rw [machine,relocate_calls];exact DirectCellWire.stack_calls p
 | clear b=>cases b <;> decide
 | done=>decide
theorem childRun {J P:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) Alphabet)
 (tag:P→Phase) (finish:Register→Phase) (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
 (code:∀p,machine (tag p)=relocate e tag finish (child p))
 {n:ℕ} {p:P} {q r:Register} {a b:J→List Bool} {s:Store}
 (h:Ticks (TM2.step child) n ⟨some p,q,a⟩ ⟨none,r,b⟩)
 (hsym:∀j,e.symbols j=Equiv.refl Bool) (ha:∀j,s (e.slot j)=a j):
 ∃u,Ticks (TM2.step machine) n (cfg (some (tag p)) q s) (cfg (some (finish r)) r u) ∧
    (∀j,u (e.slot j)=b j) ∧ (∀j,(∀k,j≠e.slot k)→u j=s j):=by
 have hrel:Related e tag finish (⟨some p,q,a⟩:TM2.Cfg (fun _:J=>Bool) P Register) (cfg (some (tag p)) q s):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change (s (e.slot j)).map (e.symbols j).symm=a j
   rw [ha,hsym];simp
 obtain ⟨u,hu,hp,hf⟩:=halt_to_next e tag finish child machine code h hrel
 refine ⟨u,hu,?_,hf⟩;intro j;have H:=congrFun hp j
 change List.map (e.symbols j).symm _=_ at H;rw [hsym] at H;simpa using H
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem clearRun (y:Bool) (xs:List Bool) (v:Register) (s:Store):
 Ticks (TM2.step machine) (xs.length+1) (cfg (some (.clear y)) v (Function.update s (if y then selectedY else selectedRow) xs))
 (cfg (some (if y then .done else .clear true)) none (Function.update s (if y then selectedY else selectedRow) [])):=by
 induction xs generalizing v with
 | nil=>cases y <;> apply ticks_one <;> simp [machine,TM2.step,TM2.stepAux,cfg,Function.update]
 | cons b bs ih=>
   have h:TM2.step machine (cfg (some (.clear y)) v (Function.update s (if y then selectedY else selectedRow) (b::bs)))=
    some (cfg (some (.clear y)) (some b) (Function.update s (if y then selectedY else selectedRow) bs)):=by
    cases y <;> simp [machine,TM2.step,TM2.stepAux,cfg,Function.update]
    all_goals funext j;by_cases hj:j=(if false then selectedY else selectedRow) <;> by_cases hk:j=(if true then selectedY else selectedRow) <;> simp_all [Function.update,selectedY,selectedRow]
   simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ticks_join (ticks_one h) (ih (some b))
theorem lookupBound (pre tail:List ℕ) (y:ℕ):
 UnaryRecordLookup.price pre y≤5*(UnaryRecordLookup.wire (pre++y::tail)).length+5:=by
 have hskip:UnaryRecordLookup.skipPrice pre=(pre.flatMap Recount.addrWire).length+pre.length:=by
   induction pre with
   | nil=>rfl
   | cons x xs ih=>simp [UnaryRecordLookup.skipPrice,Recount.addrWire] at *;omega
 have hpre:pre.length≤(pre.flatMap Recount.addrWire).length:=by
   induction pre with
   | nil=>simp
   | cons x xs ih=>simp [Recount.addrWire] at *;omega
 unfold UnaryRecordLookup.price UnaryRecordLookup.wire
 rw [hskip]
 simp [Recount.addrWire,List.flatMap_append,List.length_append]
 omega
def clock (R N L:ℕ):ℕ:=3*R+4+(3*L+5)+(5*L+5)+2*(R+R+N)+13+L+1+N+1+1


set_option maxHeartbeats 3000000 in
theorem encoded_source {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (x:Fin R) (a:Fin r) (out:List Bool):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 let y:=(T.F x a emptyMiddle).val
 ∃n≤clock R N tab.length,Ticks (TM2.step machine) n (input tab x.val a.val R out)
   (output tab x.val a.val R (DirectCellWire.word x.val R y++out)):=by
 intro tab y
 let start:=owners tab x.val a.val R out
 have h1:=CopyWord.encoded_forward_copy (List.replicate x.val false) none
 have hrel1:∀j,start (copyLayout.slot j)=(CopyWord.cfg (some (.read false)) none (List.replicate x.val false) [] [] []).stk j:=by intro j;cases j <;> rfl
 obtain ⟨s1,r1,p1,f1⟩:=childRun copyLayout Phase.copy (fun _=>.row .next) CopyWord.machine (fun _=>rfl) h1 (fun _=>rfl) hrel1
 obtain ⟨n2,hn2,h2⟩:=TwoTableRead.encoded_source_bounded T x
 let row:=PrefixRankAppend.wire (TwoColumnSource.ranks fun a=>T.F x a emptyMiddle)
 have hrel2:∀j,s1 (rowLayout.slot j)=(TwoTableRead.input x.val (TwoTableRead.sourceRows T)).stk j:=by
   intro j;cases j with
   | index=>exact p1 .forwardCopy
   | packet j=>cases j <;> exact f1 _ (by intro k; cases k <;> decide)
 obtain ⟨s2,r2,p2,f2⟩:=childRun rowLayout Phase.row (fun _=>.lookup .skip) TwoTableRead.machine (fun _=>rfl) h2 (fun _=>rfl) hrel2
 let rs:=TwoColumnSource.ranks (fun a=>T.F x a emptyMiddle)
 have hA:a.val<rs.length:=by simp [rs,TwoColumnSource.ranks]
 let pre:=rs.take a.val
 let post:=rs.drop (a.val+1)
 have hpre:pre.length=a.val:=by simp [pre,rs,TwoColumnSource.ranks]
 have hY:rs[a.val]=y:=TwoColumnSource.ranks_get (fun a=>T.F x a emptyMiddle) a
 have hrs:rs=pre++y::post:=by rw [←hY,←List.drop_eq_getElem_cons hA];exact (List.take_append_drop _ _).symm
 have h3:=UnaryRecordLookup.encoded pre y post none
 have hn3:=lookupBound pre post y
 rw [←hrs,hpre] at h3
 rw [←hrs] at hn3
 have hrel3:∀j,s2 (lookupLayout.slot j)=(UnaryRecordLookup.cfg .skip none (List.replicate a.val false) [] row [] []).stk j:=by
   intro j;cases j with
   | stream=>exact p2 (.packet .first)
   | index=>exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
   | out=>exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
   | used=>exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
   | saved=>exact (f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))
 obtain ⟨s3,r3,p3,f3⟩:=childRun lookupLayout Phase.lookup (fun _=>.cell .endCell) UnaryRecordLookup.machine (fun _=>rfl) h3 (fun _=>rfl) hrel3
 let fields:DirectCellWire.Part→List Bool:=fun
    | .x=>List.replicate x.val false | .rows=>List.replicate R true | .y=>List.replicate y false
 have h4:=DirectCellWire.encoded fields out none
 have hrel4:∀j,s3 (cellLayout.slot j)=(DirectCellWire.cfg (some .endCell) none fields [] out).stk j:=by
   intro j;cases j with
   | field i=>cases i with
     | y=>exact p3 .out
     | x=>exact (f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (p1 .source))
     | rows=>exact (f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e)))
   | saved=>exact (f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e)))
   | out=>exact (f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e)))
 obtain ⟨s4,r4,p4,f4⟩:=childRun cellLayout Phase.cell (fun _=>.clear false) DirectCellWire.machine (fun _=>rfl) h4 (fun _=>rfl) hrel4
 have hRow:s4 selectedRow=row:=(f4 _ (by intro k e;cases e)).trans (p3 .stream)
 have hY':s4 selectedY=List.replicate y false:=p4 (.field .y)
 have h5:=clearRun false row none s4
 have hEq:Function.update s4 selectedRow row=s4:=by rw [←hRow,Function.update_eq_self]
 change Ticks (TM2.step machine) _ (cfg (some (.clear false)) none (Function.update s4 selectedRow row))
   (cfg (some (.clear true)) none (Function.update s4 selectedRow [])) at h5
 rw [hEq] at h5
 let s5:=Function.update s4 selectedRow []
 have h6:=clearRun true (List.replicate y false) none s5
 have hEq2:Function.update s5 selectedY (List.replicate y false)=s5:=by
   have H:s5 selectedY=List.replicate y false:=by rw [show s5 selectedY=s4 selectedY by rfl]; exact hY'
   rw [←H,Function.update_eq_self]
 change Ticks (TM2.step machine) _ (cfg (some (.clear true)) none (Function.update s5 selectedY (List.replicate y false)))
   (cfg (some .done) none (Function.update s5 selectedY [])) at h6
 rw [hEq2] at h6
 let s6:=Function.update s5 selectedY []
 let result:=DirectCellWire.word x.val R y++out
 have he:s6=owners tab x.val a.val R result:=by
   funext j
   cases j with
   | row j=>cases j with
     | index=>have H:=p2 .index
              have H':s4 (.row .index)=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans H)
              simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H'
     | packet j=>cases j with
       | first=>simp [s6,s5,selectedY,selectedRow,Function.update,owners]
       | source=>have H:=p2 (.packet .source)
                 have H':s4 table=tab:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans H)
                 simpa [s6,s5,selectedY,selectedRow,Function.update,owners,table] using H'
       | save=>have H:=p2 (.packet .save)
               have H':s4 (.row (.packet .save))=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans H)
               simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H'
       | second=>have H:=p2 (.packet .second)
                 have H':s4 (.row (.packet .second))=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans H)
                 simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H'
   | lookup j=>cases j with
     | index=>have H:s4 (.lookup .index)=List.replicate a.val false:=(f4 _ (by intro k e;cases e)).trans (p3 .index)
              simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
     | used=>have H:s4 (.lookup .used)=[]:=(f4 _ (by intro k e;cases e)).trans (p3 .used)
             simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
     | saved=>have H:s4 (.lookup .saved)=[]:=(f4 _ (by intro k e;cases e)).trans (p3 .saved)
              simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
     | stream=>have H:s4 (.lookup .stream)=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))))
               simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
     | out=>have H:s4 (.lookup .out)=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (f1 _ (by intro k;cases k <;> intro e <;> cases e))))
            simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
   | cell j=>cases j with
     | field i=>cases i with
       | y=>simp [s6,s5,selectedY,owners]
       | x=>have H:=p4 (.field .x);change s4 rowRank=List.replicate x.val false at H;simpa [s6,s5,selectedY,selectedRow,Function.update,owners,rowRank] using H
       | rows=>have H:=p4 (.field .rows);change s4 rowCount=List.replicate R true at H;simpa [s6,s5,selectedY,selectedRow,Function.update,owners,rowCount] using H
     | saved=>have H:=p4 .saved;change s4 (.cell .saved)=[] at H;simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
     | out=>have H:=p4 .out;change s4 outputKey=DirectCellWire.word (fields .x).length (fields .rows).length (fields .y).length++out at H
            simpa [s6,s5,selectedY,selectedRow,Function.update,owners,fields,result,outputKey] using H
   | saved=>have H:s4 .saved=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (p1 .saved)))
            simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
   | reversed=>have H:s4 .reversed=[]:=(f4 _ (by intro k e;cases e)).trans ((f3 _ (by intro k;cases k <;> intro e <;> cases e)).trans ((f2 _ (by intro k e;cases e)).trans (p1 .reverseCopy)))
               simpa [s6,s5,selectedY,selectedRow,Function.update,owners] using H
 have h7:TM2.step machine (cfg (some .done) none s6)=some (output tab x.val a.val R result):=by rw [he];rfl
 have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join r1 r2) r3) r4) h5) h6) (ticks_one h7)
 refine ⟨_,?_,ht⟩
 have hnRow:row.length≤tab.length:=by
   let rows:=TwoTableRead.sourceRows T
   have hm:row∈rows:=List.mem_ofFn.mpr ⟨x,rfl⟩
   obtain ⟨pre',post',he⟩:=List.append_of_mem hm
   unfold tab TwoTableRead.tableWire
   change row.length≤(rows.flatMap TwoTableRead.rowRecord++[false]).length
   rw [he];simp [TwoTableRead.row_record_length];omega
 have hy:y<N:=(T.F x a emptyMiddle).isLt
 have hx:x.val<R:=x.isLt
 change n2≤3*tab.length+5 at hn2
 change UnaryRecordLookup.price pre y≤5*row.length+5 at hn3
 unfold clock
 simp [fields]
 omega
end SharpSparseBases.Algorithm.Binary.DirectTableCell
