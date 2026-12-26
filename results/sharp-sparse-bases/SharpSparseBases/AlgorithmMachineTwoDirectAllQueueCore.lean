module
public import SharpSparseBases.AlgorithmMachineTwoDirectSamplePivotCore
public import SharpSparseBases.AlgorithmMachineTwoDirectRound

/-! Real three-family queue assembly aliases the sampled, pivot and
fixed-row singleton generators' actual output banks. Original source
order is recovered by one reverse sample and two paid prepends. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev A:=TwoDirectSamplePivot.Bank
abbrev B:=TwoDirectQueue.Bank
abbrev Bank:=A⊕B
local instance aEq:DecidableEq A:=TwoDirectSamplePivot.bankEq
local instance bEq:DecidableEq B:=inferInstance
local instance bankEq:DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | candidates (p:TwoDirectSamplePivot.Phase) | queue (p:TwoDirectQueue.Phase) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def sampleOwner:A:=.inl (.inl TwoDirectSampleFixed.sampleOwner)
def singletonOwner:A:=.inl (.inr TwoDirectSampleFixed.singletonOwner)
def pivotOwner:A:=.inr DirectPivotHost.queue
def rowOwner:A:=.inl (.inr TwoDirectSampleFixed.rowOwner)
def finishOwner:A:=.inl (.inr TwoDirectSampleFixed.finishOwner)
def route:B→Option A
  | .rev .input=>some sampleOwner
  | .single=>some singletonOwner
  | .pivot=>some pivotOwner
  | _=>none
theorem route_cases {j:B} {k:A} (h:route j=some k):
    (j=.rev .input ∧ k=sampleOwner) ∨ (j=.single ∧ k=singletonOwner) ∨ (j=.pivot ∧ k=pivotOwner):=by
  cases j with
  | rev j=>
    cases j <;> simp [route] at h ⊢
    exact h.symm
  | single=>simp [route] at h ⊢;exact h.symm
  | pivot=>simp [route] at h ⊢;exact h.symm
  | _=>simp [route] at h
theorem route_inj {i j:B} {k:A} (hi:route i=some k) (hj:route j=some k):i=j:=by
  rcases route_cases hi with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases route_cases hj with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  all_goals first | rfl | (have e:=ha.symm.trans hb;cases e)
def candidatesLayout:Layout TwoDirectSamplePivot.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def queueSlot (j:B):Bank:=match route j with | none=>.inr j | some k=>.inl k
def queueLayout:Layout TwoDirectQueue.Alphabet Alphabet:=
  ⟨⟨queueSlot,by
    intro i j h
    cases hi:route i <;> cases hj:route j <;> simp [queueSlot,hi,hj] at h
    · exact h
    · subst_vars;exact route_inj hi hj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .candidates p=>relocate candidatesLayout Phase.candidates (fun _=>.queue (.rev .next)) (TwoDirectSamplePivot.machine p)
  | .queue p=>relocate queueLayout Phase.queue (fun _=>.done) (TwoDirectQueue.machine p)
  | .done=>.halt
def owners (a:A→List Bool) (b:B→List Bool):Bank→List Bool
  | .inl j=>a j
  | .inr j=>if (route j).isSome then [] else b j
def cfg (q:Option Phase) (a:A→List Bool) (b:B→List Bool):Cfg:=⟨q,none,owners a b⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | candidates p=>rw [machine,relocate_calls];exact TwoDirectSamplePivot.calls p
  | queue p=>rw [machine,relocate_calls];exact (TwoDirectQueue.calls p).trans (by decide)
  | _=>decide
variable {N r:ℕ}
open TwoDirectFeedback
def candidateWords (T:TwoTable N r N) (x:Fin N) (w:ℕ):A→List Bool:=
  (TwoDirectSamplePivot.output T x w (TrialList.queueWire (pivot T))).stk
def afterWords (T:TwoTable N r N) (x:Fin N) (w:ℕ):A→List Bool:=
  fun j=>if j=sampleOwner ∨ j=pivotOwner ∨ j=singletonOwner then [] else candidateWords T x w j
def beforeQueue (T:TwoTable N r N) (x:Fin N):B→List Bool:=
  TwoDirectQueue.owners (TrialList.queueWire (sample T)) (TrialList.queueWire (pivot T)) (TrialList.queueWire (single T x)) [false]
def afterQueue (T:TwoTable N r N) (x:Fin N):B→List Bool:=
  TwoDirectQueue.owners [] [] [] (TrialList.queueWire (single T x++pivot T++(sample T).reverse))
def input (T:TwoTable N r N) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.candidates (.sample (.sample (.copy .take))))) (TwoDirectSamplePivot.input T x w).stk (beforeQueue T x)
def middle (T:TwoTable N r N) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.queue (.rev .next))) (candidateWords T x w) (beforeQueue T x)
def output (T:TwoTable N r N) (x:Fin N) (w:ℕ):Cfg:=
  cfg none (afterWords T x w) (afterQueue T x)
theorem sample_exact (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    candidateWords T x w sampleOwner=TrialList.queueWire (sample T):=TwoDirectSampleFixed.sample_exact T
theorem pivot_exact (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    candidateWords T x w pivotOwner=TrialList.queueWire (pivot T):=by rfl
theorem singleton_exact (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    candidateWords T x w singletonOwner=TrialList.queueWire (single T x):=by rfl
theorem projection (T:TwoTable N r N) (x:Fin N) (w:ℕ) (after:Bool):
    let a:=if after then afterWords T x w else candidateWords T x w
    let b:=if after then afterQueue T x else beforeQueue T x
    project queueLayout (owners a b)=b:=by
  intro a b
  funext j
  change (owners a b (queueSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [queueSlot,h,owners]
  | some k=>
    rcases route_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · cases after
      · exact sample_exact T x w
      · simp [a,b,afterWords,afterQueue,queueSlot,route,owners,TwoDirectQueue.owners,ReverseFieldQueue.owners]
    · cases after
      · exact singleton_exact T x w
      · simp [a,b,afterWords,afterQueue,queueSlot,route,owners,TwoDirectQueue.owners]
    · cases after
      · exact pivot_exact T x w
      · simp [a,b,afterWords,afterQueue,queueSlot,route,owners,TwoDirectQueue.owners]
theorem candidates_stage (T:TwoTable N r N) (x:Fin N) (w n:ℕ)
    (h:Ticks (TM2.step TwoDirectSamplePivot.machine) n (TwoDirectSamplePivot.input T x w)
      (TwoDirectSamplePivot.output T x w (TrialList.queueWire (pivot T)))):
    Ticks (TM2.step machine) n (input T x w) (middle T x w):=by
  have hr:Related candidatesLayout Phase.candidates (fun _=>.queue (.rev .next))
      (TwoDirectSamplePivot.input T x w) (input T x w):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((TwoDirectSamplePivot.input T x w).stk j).map id=_
    rw [List.map_id]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next candidatesLayout Phase.candidates (fun _=>.queue (.rev .next))
      TwoDirectSamplePivot.machine machine (fun _=>rfl) h hr
  have e:u=(middle T x w).stk:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j
             change (u (.inl j)).map id=(middle T x w).stk (.inl j) at h
             simpa using h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u;exact hu
theorem queue_stage (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    Ticks (TM2.step machine) (TwoDirectQueue.price (sample T) (pivot T) (single T x)+1)
      (middle T x w) (output T x w):=by
  have h:=TwoDirectQueue.encoded (sample T) (pivot T) (single T x)
  have hr:Related queueLayout Phase.queue (fun _=>.done)
      (TwoDirectQueue.cfg (some (.rev .next)) none (TrialList.queueWire (sample T)) (TrialList.queueWire (pivot T)) (TrialList.queueWire (single T x)) [false])
      (middle T x w):=⟨rfl,rfl,projection T x w false⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next queueLayout Phase.queue (fun _=>.done) TwoDirectQueue.machine machine (fun _=>rfl) h hr
  have e:u=(output T x w).stk:=by
    funext j
    by_cases hj:∃ k,j=queueSlot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (projection T x w true) k
      change (u (queueSlot k)).map id= _ at h1
      change ((output T x w).stk (queueSlot k)).map id= _ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>
        have h1:j≠sampleOwner:=fun e=>hj ⟨.rev .input,by rw [e];rfl⟩
        have h2:j≠singletonOwner:=fun e=>hj ⟨.single,by rw [e];rfl⟩
        have h3:j≠pivotOwner:=fun e=>hj ⟨.pivot,by rw [e];rfl⟩
        simp [output,middle,cfg,owners,afterWords,h1,h2,h3]
      | inr j=>
        cases h:route j with
        | none=>exact (hj ⟨j,by simp [queueSlot,h]⟩).elim
        | some k=>simp [output,middle,cfg,owners,h]
  subst u
  exact ticks_join hu (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
