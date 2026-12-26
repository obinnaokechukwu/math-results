module
public import SharpSparseBases.AlgorithmMachineTwoRawTrial
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory

/-! Actual post-trial retirement. Literal original rank table and dense
marks, fixed dimensions and three constant seed banks are retained.
All other previous trial banks are physically drained. The actual
new record queue is moved twice to the persistent tail owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTrialRetire
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoRawWidthAlias TwoLibraryOps
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
abbrev Child:=TwoRawWidthAlias.Bank
def oldTail:Child:=.inr (.inl (base .tail))
def permanent:Child→Bool
  | .inl (.source j)=>decide (j.val=1∨j.val=2∨j.val=3)
  | .inr (.inl (.data (.inl .zeroN)))=>true
  | .inr (.inl (.data (.inl .zeroR)))=>true
  | .inr (.inl (.data (.inl .zeroC)))=>true
  | .inr (.inl (.data (.inl .table)))=>true
  | .inr (.inl (.data (.inl (.dense _))))=>true
  | _=>false
def keep (j:Child):Bool:=permanent j || decide (j=resultOwner)
abbrev D:=Fintype.card (FiniteDrain.Scratch keep)
abbrev Bank:=Child⊕Unit
local instance childEq : DecidableEq Child := inferInstance
local instance bankEq : DecidableEq Bank := inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | drain (p:FiniteDrain.Phase D) | move (b:Bool) (p:ReverseMove.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
noncomputable def slots:=FiniteDrain.scratchSlots keep
def drainLayout:Layout (@FiniteDrain.Alphabet Child) Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def moveSlot (b:Bool):ReverseMove.Bank→Bank
  | .word=>if b then .inr () else .inl resultOwner
  | .out=>if b then .inl oldTail else .inr ()
def moveLayout (b:Bool):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot b,by cases b <;> intro a b h <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def next (b:Bool):Phase:=if b then .done else .move true .move
noncomputable def machine:Phase→Stmt
  | .drain p=>relocate drainLayout Phase.drain (fun _=>.move false .move) (FiniteDrain.machine slots p)
  | .move b p=>relocate (moveLayout b) (Phase.move b) (fun _=>next b) (ReverseMove.machine p)
  | .done=>.halt
def owners (g:Child→List Bool) (tmp:List Bool):Bank→List Bool
  | .inl j=>g j | .inr _=>tmp
def cfg (p:Option Phase) (g:Child→List Bool) (tmp:List Bool):Cfg:=⟨p,none,owners g tmp⟩
def drained (g:Child→List Bool):Child→List Bool:=fun j=>if keep j then g j else []
def output (g:Child→List Bool):Child→List Bool:=
  Function.update (Function.update (drained g) resultOwner []) oldTail (g resultOwner)
theorem calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls slots p).trans (by decide)
  | move b p=>rw [machine,relocate_calls];exact ReverseMove.stack_calls p
  | done=>decide
theorem drain_run (g:Child→List Bool) (U:ℕ) (hU:∀ j,(g j).length≤U):
    ∃ n≤Fintype.card Child*(U+1)+1,Ticks (TM2.step machine) n
      (cfg (some (.drain (FiniteDrain.start D))) g [])
      (cfg (some (.move false .move)) (drained g) []):=by
  obtain ⟨n,hn,z,h,hz,hv,hs⟩:=FiniteDrain.actual_clear keep g none U hU
  have he:z=FiniteDrain.cfg none none (drained g):=by
    cases z;congr <;> try assumption
    funext j;exact hs j
  rw [he] at h
  have hr:Related drainLayout Phase.drain (fun _=>.move false .move)
    (FiniteDrain.cfg (some (FiniteDrain.start D)) none g) (cfg (some (.drain (FiniteDrain.start D))) g []):=by
      refine ⟨rfl,rfl,?_⟩;funext j;change (g j).map id=g j;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next drainLayout Phase.drain (fun _=>.move false .move)
      (FiniteDrain.machine slots) machine (fun _=>rfl) h hr
  have eq:u=owners (drained g) []:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j;change (u (.inl j)).map id=drained g j at h;change u (.inl j)=drained g j;simpa using h
    | inr j=>exact hf _ (by intro j e;cases e)
  subst u;exact ⟨n,hn,hu⟩

theorem move_stage (b:Bool) (g:Child→List Bool) (tmp:List Bool):
    let x:=if b then tmp else g resultOwner
    let y:=if b then g oldTail else tmp
    Ticks (TM2.step machine) (x.length+2) (cfg (some (.move b .move)) g tmp)
      (cfg (some (next b))
        (if b then Function.update g oldTail (x.reverse++y) else Function.update g resultOwner [])
        (if b then [] else x.reverse++y)):=by
  intro x y
  have h:=ReverseMove.encoded x y none
  have hr:Related (moveLayout b) (Phase.move b) (fun _=>next b)
    (ReverseMove.cfg (some .move) none x y) (cfg (some (.move b .move)) g tmp):=by
      refine ⟨rfl,rfl,?_⟩;funext j;cases b <;> cases j <;> simp [project,moveLayout,moveSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners,x,y]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (moveLayout b) (Phase.move b) (fun _=>next b)
      ReverseMove.machine machine (fun _=>rfl) h hr
  have eq:u=owners (if b then Function.update g oldTail (x.reverse++y) else Function.update g resultOwner [])
        (if b then [] else x.reverse++y):=by
    funext j
    cases b with
    | false=>
      cases j with
      | inl j=>
        by_cases hj:j=resultOwner
        · subst j;have hh:=congrFun hp .word;change (u (.inl resultOwner)).map id=[] at hh;simpa [owners] using hh
        · have h':=hf (.inl j) (by intro k;cases k with | word=>exact fun e=>hj (Sum.inl.inj e) | out=>intro e;cases e)
          simpa [owners,cfg,hj] using h'
      | inr j=>cases j;have hh:=congrFun hp .out;change (u (.inr ())).map id=x.reverse++y at hh;simpa [owners] using hh
    | true=>
      cases j with
      | inl j=>
        by_cases hj:j=oldTail
        · subst j;have hh:=congrFun hp .out;change (u (.inl oldTail)).map id=x.reverse++y at hh;simpa [owners] using hh
        · have h':=hf (.inl j) (by intro k;cases k with | out=>exact fun e=>hj (Sum.inl.inj e) | word=>intro e;cases e)
          simpa [owners,cfg,hj] using h'
      | inr j=>cases j;have hh:=congrFun hp .word;change (u (.inr ())).map id=[] at hh;simpa [owners] using hh
  subst u;exact hu
theorem encoded (g:Child→List Bool) (U:ℕ) (hU:∀ j,(g j).length≤U):
    ∃ n≤Fintype.card Child*(U+1)+2*U+6,Ticks (TM2.step machine) n
      (cfg (some (.drain (FiniteDrain.start D))) g []) (cfg none (output g) []):=by
  obtain ⟨n,hn,h1⟩:=drain_run g U hU
  have hres:drained g resultOwner=g resultOwner:=by simp [drained,keep]
  have htail:drained g oldTail=[]:=by rfl
  have h2:=move_stage false (drained g) []
  simp only [Bool.false_eq_true,ite_false,List.append_nil,next,hres] at h2
  let s:=Function.update (drained g) resultOwner []
  have hs:s oldTail=[]:=by unfold s;rw [Function.update_of_ne (by decide : oldTail≠resultOwner),htail]
  have h3:=move_stage true s (g resultOwner).reverse
  simp only [ite_true,List.length_reverse,List.reverse_reverse,hs,List.append_nil,next] at h3
  have h4:Ticks (TM2.step machine) 1 (cfg (some .done) (output g) []) (cfg none (output g) []):=ticks_one rfl
  refine ⟨n+(g resultOwner).length+2+((g resultOwner).length+2)+1,?_,?_⟩
  · have h:=hU resultOwner;omega
  · have hh:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    convert hh using 1 <;> omega
end SharpSparseBases.Algorithm.Binary.TwoTrialRetire
