module
public import SharpSparseBases.AlgorithmMachinePivotMarkRead
public import SharpSparseBases.AlgorithmMachineAxisOneHot
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Actual reusable pivot-column mark stage. The last-coordinate mask is
generated from the physical low/high counters. Stored row and tuple
masks are copied, not recreated, and retained. Original incidence is
preserved. The actual mark word is serialized; temporary concatenated
box is physically drained, so the same banks can be reused for the next column. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotColumnMarkStep
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | hot (b:AxisOneHot.Bank) | mark (b:PivotMarkRead.Bank) | row | mid | saved | rev | emitRev | emitCount | out
deriving DecidableEq, Repr, Fintype
inductive Phase | hot (p:AxisOneHot.Phase) | copy (b:Bool) (p:CopyWord.Phase)
  | mark (p:PivotMarkRead.Phase) | emit (p:FieldEmit.Phase) | marker | clear | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def part (i:Fin 3):Bank:=.mark (.box (.part i))
def rowBank:Bank:=.mark (.read (.read .data))
def markBank:Bank:=.mark (.read .marks)
def hotSlot:AxisOneHot.Bank→Bank | .out=>part 2 | b=>.hot b
def hotLayout:Layout AxisOneHot.Alphabet Alphabet:=
  ⟨⟨hotSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (b:Bool):CopyWord.Bank→Bank
  | .source=>if b then .mid else .row
  | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>part (if b then 1 else 0)
def copyLayout (b:Bool):Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot b,by intro a c h;cases b <;> cases a <;> cases c <;> simp_all [copySlot,part]⟩,fun _=>Equiv.refl Bool⟩
def markLayout:Layout PivotMarkRead.Alphabet Alphabet:=
  ⟨⟨Bank.mark,fun _ _ h=>Bank.mark.inj h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:FieldEmit.Bank→Bank | .word=>markBank | .rev=>.emitRev | .count=>.emitCount | .out=>.out
def emitLayout:Layout FieldEmit.Alphabet Alphabet:=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .hot p=>relocate hotLayout Phase.hot (fun _=>.copy false (.read false)) (AxisOneHot.machine p)
  | .copy b p=>relocate (copyLayout b) (Phase.copy b)
      (fun _=>if b then .mark (.concat (.take 2 .move)) else .copy true (.read false)) (CopyWord.machine p)
  | .mark p=>relocate markLayout Phase.mark (fun _=>.emit .read) (PivotMarkRead.machine p)
  | .emit p=>relocate emitLayout Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .out (fun _=>true) (.goto fun _=>.clear)
  | .clear=>.pop rowBank (fun _ b=>b) (.branch Option.isSome (.goto fun _=>.clear) (.goto fun _=>.done))
  | .done=>.halt
def owners (lo hi row mid:List Bool) (parts:Fin 3→List Bool) (inc box marks out:List Bool):Bank→List Bool
  | .hot b=>AxisOneHot.owners lo hi [] [] b
  | .mark b=>PivotMarkRead.owners parts box inc [] marks b
  | .row=>row | .mid=>mid | .out=>out | _=>[]
def cfg (p:Option Phase) (v:Register) (lo hi row mid:List Bool) (parts:Fin 3→List Bool) (inc box marks out:List Bool):Cfg:=
  ⟨p,v,owners lo hi row mid parts inc box marks out⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | hot p=>rw [machine,relocate_calls];exact (AxisOneHot.stack_calls p).trans (by decide)
  | copy b p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | mark p=>rw [machine,relocate_calls];exact PivotMarkRead.stack_calls p
  | emit p=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls p).trans (by decide)
  | _=>decide

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem hotRun (lo hi row mid inc out:List Bool) (v:Register):
    let last:=AxisOneHot.oneHot lo.length hi.length
    Ticks (TM2.step machine) (2*(lo.length+hi.length)+6)
      (cfg (some (.hot (.read true))) v lo hi row mid (fun _=>[]) inc [] [] out)
      (cfg (some (.copy false (.read false))) none lo hi row mid ![[],[],last] inc [] [] out):=by
  intro last
  have h:=AxisOneHot.encoded_onehot lo hi [] v
  simp only [List.append_nil] at h
  apply liftExact hotLayout Phase.hot (fun _=>.copy false (.read false)) AxisOneHot.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | mark b=>cases b with
      | box b=>cases b with
        | part i=>fin_cases i <;> first | rfl | exact (hj .out rfl).elim
        | _=>rfl
      | _=>rfl
    | _=>rfl
theorem copyRow (lo hi row mid last inc out:List Bool):
    Ticks (TM2.step machine) (3*row.length+4)
      (cfg (some (.copy false (.read false))) none lo hi row mid ![[],[],last] inc [] [] out)
      (cfg (some (.copy true (.read false))) none lo hi row mid ![row,[],last] inc [] [] out):=by
  apply liftExact (copyLayout false) (Phase.copy false) (fun _=>.copy true (.read false)) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy row none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | mark b=>cases b with
      | box b=>cases b with
        | part i=>fin_cases i <;> first | rfl | exact (hj .forwardCopy rfl).elim
        | _=>rfl
      | _=>rfl
    | _=>rfl
theorem copyMid (lo hi row mid last inc out:List Bool):
    Ticks (TM2.step machine) (3*mid.length+4)
      (cfg (some (.copy true (.read false))) none lo hi row mid ![row,[],last] inc [] [] out)
      (cfg (some (.mark (.concat (.take 2 .move)))) none lo hi row mid ![row,mid,last] inc [] [] out):=by
  apply liftExact (copyLayout true) (Phase.copy true) (fun _=>.mark (.concat (.take 2 .move))) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy mid none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | mark b=>cases b with
      | box b=>cases b with
        | part i=>fin_cases i <;> first | rfl | exact (hj .forwardCopy rfl).elim
        | _=>rfl
      | _=>rfl
    | _=>rfl
theorem markRun (lo hi row mid last out:List Bool) (cs:List Recount.Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<(row++mid++last).length):
    let inc:=Recount.recountWire cs
    Ticks (TM2.step machine) (2*(row.length+mid.length+last.length)+13+2*inc.length+3+Recount.clock cs+1)
      (cfg (some (.mark (.concat (.take 2 .move)))) none lo hi row mid ![row,mid,last] inc [] [] out)
      (cfg (some (.emit .read)) none lo hi row mid (fun _=>[]) inc (row++mid++last) (cs.map (Recount.requestHit (row++mid++last))) out):=by
  intro inc
  apply liftExact markLayout Phase.mark (fun _=>.emit .read) PivotMarkRead.machine (fun _=>rfl) (PivotMarkRead.encoded row mid last cs h)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | mark b=>exact (hj b rfl).elim | _=>rfl

theorem emitRun (lo hi row mid inc box marks out:List Bool):
    Ticks (TM2.step machine) (3*marks.length+5)
      (cfg (some (.emit .read)) none lo hi row mid (fun _=>[]) inc box marks out)
      (cfg (some .marker) none lo hi row mid (fun _=>[]) inc box [] (FieldParse.wire marks++out)):=by
  apply liftExact emitLayout Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl) (FieldEmit.encoded_field marks out none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj
    cases j with
    | out=>exact (hj .out rfl).elim
    | mark b=>cases b with
      | read b=>cases b <;> first | rfl | exact (hj .word rfl).elim
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem markerStep (lo hi row mid inc box marks out:List Bool):
    TM2.step machine (cfg (some .marker) none lo hi row mid (fun _=>[]) inc box [] (FieldParse.wire marks++out))=
      some (cfg (some .clear) none lo hi row mid (fun _=>[]) inc box [] (true::FieldParse.wire marks++out)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem clearRun (lo hi row mid inc box out:List Bool) (v:Register):
    Ticks (TM2.step machine) (box.length+2)
      (cfg (some .clear) v lo hi row mid (fun _=>[]) inc box [] out)
      (cfg none none lo hi row mid (fun _=>[]) inc [] [] out):=by
  induction box generalizing v with
  | nil=>
    have h1:TM2.step machine (cfg (some .clear) v lo hi row mid (fun _=>[]) inc [] [] out)=
      some (cfg (some .done) none lo hi row mid (fun _=>[]) inc [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,rowBank,PivotMarkRead.owners,Recount.owners,RowLookup.owners]
    have h2:TM2.step machine (cfg (some .done) none lo hi row mid (fun _=>[]) inc [] [] out)=
      some (cfg none none lo hi row mid (fun _=>[]) inc [] [] out):=rfl
    simpa using ticks_join (ticks_one h1) (ticks_one h2)
  | cons x box ih=>
    have h1:TM2.step machine (cfg (some .clear) v lo hi row mid (fun _=>[]) inc (x::box) [] out)=
      some (cfg (some .clear) (some x) lo hi row mid (fun _=>[]) inc box [] out):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,rowBank,PivotMarkRead.owners,Recount.owners,RowLookup.owners,Function.update]
      funext k;cases k with
      | mark b=>cases b with
        | read b=>cases b with
          | read b=>cases b <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h1) (ih (some x))

theorem encoded_column (lo hi row mid out:List Bool) (cs:List Recount.Request) (v:Register)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<(row++mid++AxisOneHot.oneHot lo.length hi.length).length):
    let last:=AxisOneHot.oneHot lo.length hi.length
    let box:=row++mid++last
    let inc:=Recount.recountWire cs
    let marks:=cs.map (Recount.requestHit box)
    ∃n≤2*(lo.length+hi.length)+6+3*row.length+4+3*mid.length+4+
      (2*(row.length+mid.length+last.length)+13+2*inc.length+3+Recount.clock cs+1)+
      3*marks.length+5+1+box.length+2,
      Ticks (TM2.step machine) n
        (cfg (some (.hot (.read true))) v lo hi row mid (fun _=>[]) inc [] [] out)
        (cfg none none lo hi row mid (fun _=>[]) inc [] [] (true::FieldParse.wire marks++out)):=by
  intro last box inc marks
  have h1:=hotRun lo hi row mid inc out v
  have h2:=copyRow lo hi row mid last inc out
  have h3:=copyMid lo hi row mid last inc out
  have h4:=markRun lo hi row mid last out cs h
  have h5:=emitRun lo hi row mid inc box marks out
  have h6:=ticks_one (markerStep lo hi row mid inc box marks out)
  have h7:=clearRun lo hi row mid inc box (true::FieldParse.wire marks++out) none
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7⟩
  dsimp [inc]
  omega
end SharpSparseBases.Algorithm.Binary.PivotColumnMarkStep
