module
public import SharpSparseBases.AlgorithmMachineDirectTableCell
public import SharpSparseBases.AlgorithmMachinePivotTokenField
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectRequestLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
open DirectTableCell (rowRank rowCount target outputKey)
abbrev Bank:=DirectTableCell.Bank
abbrev Alphabet:=DirectTableCell.Alphabet
abbrev Register:=DirectTableCell.Register
abbrev Store:=DirectTableCell.Store
inductive Phase | nextTarget | reset (p:InitialMaskField.Phase) | clear | nextRow
 | cell (p:DirectTableCell.Phase) | requestMark | done
 deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def cfg (p:Option Phase) (v:Register) (s:Store):Cfg:=⟨p,v,s⟩
def layout:Layout Alphabet Alphabet:=⟨Function.Embedding.refl _,fun _=>Equiv.refl Bool⟩
def resetSlot:InitialMaskField.Bank→Bank
 | .input=>rowCount | .saved=>.saved | .mask=>rowRank | .radix=>.reversed
def resetLayout:Layout InitialMaskField.Alphabet Alphabet:=
 ⟨⟨resetSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .nextTarget=>.pop target (fun _ b=>b) (.branch Option.isSome
    (.push outputKey (fun _=>false) (.load (fun _=>none) (.goto fun _=>.reset (.read true)))) (.goto fun _=>.done))
 | .reset p=>relocate resetLayout Phase.reset (fun _=>.clear) (InitialMaskField.machine false p)
 | .clear=>.pop .reversed (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.nextRow))
 | .nextRow=>.pop rowRank (fun _ b=>b) (.branch Option.isSome
    (.load (fun _=>none) (.goto fun _=>.cell (.copy (.read false)))) (.goto fun _=>.requestMark))
 | .cell p=>relocate layout Phase.cell (fun _=>.nextRow) (DirectTableCell.machine p)
 | .requestMark=>.push outputKey (fun _=>true) (.goto fun _=>.nextTarget)
 | .done=>.load (fun _=>none) .halt
def input (tab:List Bool) (R r:ℕ):Cfg:=cfg (some .nextTarget) none (DirectTableCell.owners tab 0 r R [false])
def output (tab:List Bool) (R:ℕ) (out:List Bool):Cfg:=cfg none none (DirectTableCell.owners tab 0 0 R out)
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
 cases p with
 | reset p=>rw [machine,relocate_calls];exact InitialMaskField.stack_calls false p
 | cell p=>rw [machine,relocate_calls];exact (DirectTableCell.stack_calls p).trans (by decide)
 | nextTarget=>decide
 | clear=>decide
 | nextRow=>decide
 | requestMark=>decide
 | done=>decide

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem clearRun (xs:List Bool) (v:Register) (s:Store):
 Ticks (TM2.step machine) (xs.length+1)
  (cfg (some .clear) v (Function.update s .reversed xs))
  (cfg (some .nextRow) none (Function.update s .reversed [])):=by
 induction xs generalizing v with
 | nil=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,Function.update]
 | cons b bs ih=>
   have h:TM2.step machine (cfg (some .clear) v (Function.update s .reversed (b::bs)))=
      some (cfg (some .clear) (some b) (Function.update s .reversed bs)):=by
     simp [machine,TM2.step,TM2.stepAux,cfg,Function.update]
     all_goals funext j;by_cases hj:j=.reversed <;> simp_all
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h) (ih (some b))

set_option linter.unusedSimpArgs false in
theorem resetRun (tab:List Bool) (R a:ℕ) (tail:List Bool):
 Ticks (TM2.step machine) (2*R+3+(R-1+1))
   (cfg (some (.reset (.read true))) none (DirectTableCell.owners tab 0 a R tail))
   (cfg (some .nextRow) none (DirectTableCell.owners tab R a R tail)):=by
 let start:=DirectTableCell.owners tab 0 a R tail
 let finish:=DirectTableCell.owners tab R a R tail
 have hc:=PivotTokenField.encoded false (List.replicate R true) []
 have rel:Related resetLayout Phase.reset (fun _=>.clear)
   (InitialMaskField.cfg (some (.read true)) none (List.replicate R true) [] [] [])
   (cfg (some (.reset (.read true))) none start):=by
   refine ⟨rfl,rfl,?_⟩
   funext j;cases j <;> simp [project,resetLayout,resetSlot,cfg,start,DirectTableCell.owners,InitialMaskField.cfg,InitialMaskField.owners,rowRank,rowCount]
 obtain ⟨s,h,p,f⟩:=halt_to_next resetLayout Phase.reset (fun _=>.clear) (InitialMaskField.machine false) machine (fun _=>rfl) hc rel
 have proj:∀j,s (resetSlot j)=(InitialMaskField.output false R []).stk j:=by
   intro j;have H:=congrFun p j
   change List.map (Equiv.refl Bool).symm (s (resetSlot j))=_ at H
   simpa [InitialMaskField.output,InitialMaskField.cfg] using H
 have es:s=Function.update finish .reversed (List.replicate (R-1) false):=by
   funext j
   cases j with
   | saved=>exact proj .saved
   | reversed=>exact proj .radix
   | cell j=>cases j with
     | field k=>cases k with
       | x=>simpa [resetSlot,finish,DirectTableCell.owners,InitialMaskField.output,InitialMaskField.cfg,InitialMaskField.owners,rowRank] using proj .mask
       | rows=>exact proj .input
       | y=>exact f _ (by intro k;cases k <;> intro h <;> cases h)
     | saved=>exact f _ (by intro k;cases k <;> intro h <;> cases h)
     | out=>exact f _ (by intro k;cases k <;> intro h <;> cases h)
   | row j=>cases j with
     | index=>exact f _ (by intro k;cases k <;> decide)
     | packet j=>cases j <;> exact f _ (by intro k; cases k <;> decide)
   | lookup j=>cases j <;> exact f _ (by intro k; cases k <;> decide)
 rw [es] at h
 have h2:=clearRun (List.replicate (R-1) false) none finish
 have e:Function.update finish .reversed []=finish:=by
   rw [←show finish .reversed=[] by rfl,Function.update_eq_self]
 rw [e] at h2
 simpa using ticks_join h h2

set_option linter.unusedSimpArgs false in
theorem cellRun {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
 (x:Fin R) (a:Fin r) (out:List Bool):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 let y:=(T.F x a emptyMiddle).val
 ∃n≤DirectTableCell.clock R N tab.length,Ticks (TM2.step machine) n
   (cfg (some (.cell (.copy (.read false)))) none (DirectTableCell.owners tab x.val a.val R out))
   (cfg (some .nextRow) none (DirectTableCell.owners tab x.val a.val R (DirectCellWire.word x.val R y++out))):=by
 intro tab y
 obtain ⟨n,hn,h⟩:=DirectTableCell.encoded_source T x a out
 have rel:Related layout Phase.cell (fun _=>.nextRow) (DirectTableCell.input tab x.val a.val R out)
   (cfg (some (.cell (.copy (.read false)))) none (DirectTableCell.owners tab x.val a.val R out)):=by
   refine ⟨rfl,rfl,?_⟩;funext j;simp [project,layout,cfg,DirectTableCell.input,DirectTableCell.cfg]
 obtain ⟨s,H,hp,_⟩:=halt_to_next layout Phase.cell (fun _=>.nextRow) DirectTableCell.machine machine (fun _=>rfl) h rel
 have he:s=DirectTableCell.owners tab x.val a.val R (DirectCellWire.word x.val R y++out):=by
   funext j;have e:=congrFun hp j
   change List.map (Equiv.refl Bool).symm (s j)=_ at e
   simpa [DirectTableCell.output,DirectTableCell.cfg] using e
 rw [he] at H
 exact ⟨n,hn,H⟩

def rowWords {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (a:Fin r):List (List Bool):=
 List.ofFn fun x:Fin R=>DirectCellWire.word x.val R (T.F x a emptyMiddle).val
def targetWords {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):List (List Bool):=
 List.ofFn fun a:Fin r=>true::((rowWords T a).flatten++[false])

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem rowPop (tab:List Bool) (a R n:ℕ) (out:List Bool):
 TM2.step machine (cfg (some .nextRow) none (DirectTableCell.owners tab (n+1) a R out))=
 some (cfg (some (.cell (.copy (.read false)))) none (DirectTableCell.owners tab n a R out)):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,DirectTableCell.owners,rowRank,List.replicate_succ]
 all_goals funext j;cases j with
 | cell j=>cases j with
   | field k=>cases k <;> rfl
   | saved=>rfl | out=>rfl
 | row j=>cases j with
   | index=>rfl | packet k=>cases k <;> rfl
 | lookup j=>cases j <;> rfl
 | saved=>rfl | reversed=>rfl

set_option linter.unusedSimpArgs false in
theorem rowEnd (tab:List Bool) (a R:ℕ) (out:List Bool):
 TM2.step machine (cfg (some .nextRow) none (DirectTableCell.owners tab 0 a R out))=
 some (cfg (some .requestMark) none (DirectTableCell.owners tab 0 a R out)):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,DirectTableCell.owners,rowRank]

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem targetPop (tab:List Bool) (a R:ℕ) (out:List Bool):
 TM2.step machine (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 (a+1) R out))=
 some (cfg (some (.reset (.read true))) none (DirectTableCell.owners tab 0 a R (false::out))):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,DirectTableCell.owners,target,outputKey,List.replicate_succ]
 all_goals funext j;cases j with
 | lookup j=>cases j <;> rfl
 | row j=>cases j with
   | index=>rfl | packet k=>cases k <;> rfl
 | cell j=>cases j with
   | field k=>cases k <;> rfl
   | saved=>rfl | out=>rfl
 | saved=>rfl | reversed=>rfl

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
theorem markStep (tab:List Bool) (a R:ℕ) (out:List Bool):
 TM2.step machine (cfg (some .requestMark) none (DirectTableCell.owners tab 0 a R out))=
 some (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 a R (true::out))):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,DirectTableCell.owners,outputKey]
 funext j;cases j with
 | cell j=>cases j with
   | field k=>cases k <;> rfl
   | saved=>rfl | out=>rfl
 | row j=>cases j with
   | index=>rfl | packet k=>cases k <;> rfl
 | lookup j=>cases j <;> rfl
 | saved=>rfl | reversed=>rfl

theorem targetEnd (tab:List Bool) (R:ℕ) (out:List Bool):
 Ticks (TM2.step machine) 2 (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 0 R out))
  (output tab R out):=by
 exact ticks_join (ticks_one (show TM2.step machine (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 0 R out))=some (cfg (some .done) none (DirectTableCell.owners tab 0 0 R out)) from by simp [machine,TM2.step,TM2.stepAux,cfg,DirectTableCell.owners,target]))
  (ticks_one (show TM2.step machine (cfg (some .done) none (DirectTableCell.owners tab 0 0 R out))=some (output tab R out) from rfl))


def rowClock (R N L:ℕ):ℕ:=R*(DirectTableCell.clock R N L+1)+1
def blockClock (R N L:ℕ):ℕ:=1+(2*R+3+(R-1+1))+rowClock R N L+1
def clock (R r N L:ℕ):ℕ:=r*blockClock R N L+2

theorem rowsRun {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
 (a:Fin r) (n:ℕ) (hn:n≤R) (out:List Bool):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃k≤n*(DirectTableCell.clock R N tab.length+1)+1,Ticks (TM2.step machine) k
 (cfg (some .nextRow) none (DirectTableCell.owners tab n a.val R out))
 (cfg (some .requestMark) none (DirectTableCell.owners tab 0 a.val R (((rowWords T a).take n).flatten++out))):=by
 intro tab
 induction n generalizing out with
 | zero=>exact ⟨1,by simp,by simpa using ticks_one (rowEnd tab a.val R out)⟩
 | succ n ih=>
   let x:Fin R:=⟨n,by omega⟩
   let cell:=DirectCellWire.word n R (T.F x a emptyMiddle).val
   obtain ⟨k,hk,h⟩:=cellRun T x a out
   obtain ⟨j,hj,H⟩:=ih (by omega) (cell++out)
   have h1:=ticks_one (rowPop tab a.val R n out)
   have e:((rowWords T a).take (n+1)).flatten++out=((rowWords T a).take n).flatten++(cell++out):=by
     rw [List.take_succ_eq_append_getElem (show n<(rowWords T a).length by simp [rowWords];omega),List.flatten_append]
     simp [rowWords,cell,x,List.append_assoc]
   rw [e]
   have hr:=ticks_join (ticks_join h1 h) H
   refine ⟨_,?_,hr⟩
   change k≤DirectTableCell.clock R N tab.length at hk
   rw [Nat.succ_mul]
   omega

theorem blockRun {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
 (a:Fin r) (out:List Bool):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃k≤blockClock R N tab.length,Ticks (TM2.step machine) k
  (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 (a.val+1) R out))
  (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 a.val R (true::((rowWords T a).flatten++false::out)))):=by
 intro tab
 have h1:=ticks_one (targetPop tab a.val R out)
 have h2:=resetRun tab R a.val (false::out)
 obtain ⟨k,hk,h3⟩:=rowsRun T a R le_rfl (false::out)
 have len:(rowWords T a).length=R:=by simp [rowWords]
 have ht:(rowWords T a).take R=rowWords T a:=List.take_of_length_le (by omega)
 rw [ht] at h3
 -- restore the source row count after rewriting only the take argument
 have h4:=ticks_one (markStep tab a.val R ((rowWords T a).flatten++false::out))
 refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩
 change k≤R*(DirectTableCell.clock R N tab.length+1)+1 at hk
 unfold blockClock rowClock
 omega

theorem targetsRun {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N))
 (n:ℕ) (hn:n≤r) (out:List Bool):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃k≤n*blockClock R N tab.length+2,Ticks (TM2.step machine) k
 (cfg (some .nextTarget) none (DirectTableCell.owners tab 0 n R out))
 (output tab R (((targetWords T).take n).flatten++out)):=by
 intro tab
 induction n generalizing out with
 | zero=>exact ⟨2,by simp,by simpa using targetEnd tab R out⟩
 | succ n ih=>
   let a:Fin r:=⟨n,by omega⟩
   let block:=true::((rowWords T a).flatten++[false])
   obtain ⟨k,hk,h⟩:=blockRun T a out
   have e1:true::((rowWords T a).flatten++false::out)=block++out:=by simp [block,List.append_assoc]
   rw [e1] at h
   obtain ⟨j,hj,H⟩:=ih (by omega) (block++out)
   have e:((targetWords T).take (n+1)).flatten++out=((targetWords T).take n).flatten++(block++out):=by
     rw [List.take_succ_eq_append_getElem (show n<(targetWords T).length by simp [targetWords];omega),List.flatten_append]
     simp [targetWords,block,a,List.append_assoc]
   rw [e]
   refine ⟨_,?_,ticks_join h H⟩
   change k≤blockClock R N tab.length at hk
   rw [Nat.succ_mul]
   omega

theorem encoded_all {R r N:ℕ} {Z:Fin 0→Type} (T:SolvedTable (Fin R) (Fin r) Z (Fin N)):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃k≤clock R r N tab.length,Ticks (TM2.step machine) k (input tab R r)
 (output tab R ((targetWords T).flatten++[false])):=by
 intro tab
 obtain ⟨k,hk,h⟩:=targetsRun T r le_rfl [false]
 have ht:(targetWords T).take r=targetWords T:=List.take_of_length_le (by simp [targetWords])
 rw [ht] at h
 exact ⟨k,hk,h⟩
end SharpSparseBases.Algorithm.Binary.DirectRequestLoop
