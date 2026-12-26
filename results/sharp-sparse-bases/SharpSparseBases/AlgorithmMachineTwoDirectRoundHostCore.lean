module
public import SharpSparseBases.AlgorithmMachineTwoDirectAllQueueBounds
public import SharpSparseBases.AlgorithmMachineTwoCompletionLedger

/-! Shared original direct source round: the actual residual compression
reads the current physical residual side; emitted exact candidate queue
aliases the physical recount input; the actual completion ledger reads
the current box and computed finish row/column; then source feedback
updates current/residual in the alternate bank pair. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev F:=DynamicLoop.Bank
abbrev C:=TwoResidualCandidates.Bank
abbrev L:=TwoCompletionLedger.Bank
abbrev Bank:=F⊕(C⊕L)
local instance fEq:DecidableEq F:=inferInstance
local instance cEq:DecidableEq C:=TwoResidualCandidates.bankEq
local instance lEq:DecidableEq L:=inferInstance
local instance bankEq:DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | gen (side:Bool) (p:TwoResidualCandidates.Phase)
  | ledger (side:Bool) (p:TwoCompletionLedger.Phase) | feedback (side:Bool) (p:RoundFeedbackKernel.Phase) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def currentKey (side:Bool):F:=.inner (DynamicLoop.swap side .current)
def residualKey (side:Bool):F:=.inner (DynamicLoop.swap side DynamicRound.residualBank)
def queueKey:F:=.inner (.list .queue)
def genRoute (side:Bool):C→Option F
  | .inl (.matrix .maskOrig)=>some (residualKey side)
  | .inr (.inr (.rev .out))=>some queueKey
  | _=>none
theorem gen_cases {side:Bool} {j:C} {k:F} (h:genRoute side j=some k):
    (j=.inl TwoResidualPrepare.residual ∧ k=residualKey side) ∨
    (j=.inr TwoResidualCandidates.queueOwner ∧ k=queueKey):=by
  cases j with
  | inl j=>cases j with
    | matrix j=>
      cases j <;> simp [genRoute,TwoResidualPrepare.residual] at h ⊢
      exact h.symm
    | _=>simp [genRoute] at h
  | inr j=>cases j with
    | inr j=>cases j with
      | rev j=>
        cases j <;> simp [genRoute,TwoResidualCandidates.queueOwner,TwoDirectQueue.outOwner] at h ⊢
        exact h.symm
      | _=>simp [genRoute] at h
    | _=>simp [genRoute] at h
theorem gen_inj (side:Bool) {i j:C} {k:F} (hi:genRoute side i=some k) (hj:genRoute side j=some k):i=j:=by
  rcases gen_cases hi with ⟨rfl,ha⟩|⟨rfl,ha⟩ <;> rcases gen_cases hj with ⟨rfl,hb⟩|⟨rfl,hb⟩
  all_goals first | rfl | (have e:=ha.symm.trans hb;cases side <;> cases e)
def genSlot (side:Bool) (j:C):Bank:=match genRoute side j with | none=>.inr (.inl j) | some k=>.inl k
def genLayout (side:Bool):Layout TwoResidualCandidates.Alphabet Alphabet:=
  ⟨⟨genSlot side,by
    intro i j h
    cases hi:genRoute side i <;> cases hj:genRoute side j <;> simp [genSlot,hi,hj] at h
    · exact h
    · subst_vars;exact gen_inj side hi hj⟩,fun _=>Equiv.refl Bool⟩
def ledgerRoute (side:Bool):L→Option Bank
  | .now .current=>some (.inl (currentKey side))
  | .now .row=>some (.inr (.inl (.inr TwoResidualCandidates.rowOwner)))
  | .now .col=>some (.inr (.inl (.inr TwoResidualCandidates.finishOwner)))
  | _=>none
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem ledger_cases {side:Bool} {j:L} {k:Bank} (h:ledgerRoute side j=some k):
    (j=.now .current ∧ k=.inl (currentKey side)) ∨
    (j=.now .row ∧ k=.inr (.inl (.inr TwoResidualCandidates.rowOwner))) ∨
    (j=.now .col ∧ k=.inr (.inl (.inr TwoResidualCandidates.finishOwner))):=by
  cases j with
  | now j=>cases j <;> simp [ledgerRoute] at h ⊢ <;> exact h.symm
  | _=>simp [ledgerRoute] at h
theorem ledger_inj (side:Bool) {i j:L} {k:Bank} (hi:ledgerRoute side i=some k) (hj:ledgerRoute side j=some k):i=j:=by
  rcases ledger_cases hi with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases ledger_cases hj with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  all_goals first | rfl | (have e:=ha.symm.trans hb;cases e)
def ledgerSlot (side:Bool) (j:L):Bank:=match ledgerRoute side j with | none=>.inr (.inr j) | some k=>k
def ledgerLayout (side:Bool):Layout TwoCompletionLedger.Alphabet Alphabet:=
  ⟨⟨ledgerSlot side,by
    intro i j h
    cases hi:ledgerRoute side i <;> cases hj:ledgerRoute side j
    · simpa [ledgerSlot,hi,hj] using h
    · rcases ledger_cases hj with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [ledgerSlot,hi,hj] at h
    · rcases ledger_cases hi with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [ledgerSlot,hi,hj] at h
    · have e:=h
      simp [ledgerSlot,hi,hj] at e
      subst_vars;exact ledger_inj side hi hj⟩,fun _=>Equiv.refl Bool⟩
def feedbackLayout:Layout RoundFeedbackKernel.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .gen s p=>relocate (genLayout s) (Phase.gen s) (fun _=>.ledger s (.now (.copy 0 .take))) (TwoResidualCandidates.machine p)
  | .ledger s p=>relocate (ledgerLayout s) (Phase.ledger s) (fun _=>.feedback s (.seed s)) (TwoCompletionLedger.machine p)
  | .feedback s p=>relocate feedbackLayout (Phase.feedback s) (fun _=>.done) (RoundFeedbackKernel.machine p)
  | .done=>.halt
def owners (side:Bool) (f:F→List Bool) (c:C→List Bool) (l:L→List Bool):Bank→List Bool
  | .inl j=>f j
  | .inr (.inl j)=>if (genRoute side j).isSome then [] else c j
  | .inr (.inr j)=>if (ledgerRoute side j).isSome then [] else l j
def cfg (q:Option Phase) (side:Bool) (f:F→List Bool) (c:C→List Bool) (l:L→List Bool):Cfg:=⟨q,none,owners side f c l⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | gen s p=>rw [machine,relocate_calls];exact TwoResidualCandidates.calls p
  | ledger s p=>rw [machine,relocate_calls];exact (TwoCompletionLedger.calls p).trans (by decide)
  | feedback s p=>rw [machine,relocate_calls];exact (RoundFeedbackKernel.stack_calls p).trans (by decide)
  | _=>decide
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
