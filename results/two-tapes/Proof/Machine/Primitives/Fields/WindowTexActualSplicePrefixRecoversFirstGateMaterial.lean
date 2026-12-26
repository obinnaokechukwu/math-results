module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real paid splice row identifies its old gate exactly: an
old-range input produces a new-range state iff that old input is
the literal handoff mode. This is a statement of the actual table. -/
theorem texActualOldSpliceRowEntersNewIffMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate : Fin n) (launch : Fin m)
    (c : Configuration n a b) :
    n≤(step (phaseSpliceTable old next gate launch) (phaseSpliceOldCfg m c)).state.val ↔ c.state=gate := by
  have inside : (phaseSpliceOldMode m c.state).val<n := c.state.isLt
  have index : (⟨(phaseSpliceOldMode m c.state).val,inside⟩ : Fin n)=c.state := Fin.ext rfl
  change n≤(phaseSpliceTable old next gate launch (phaseSpliceOldMode m c.state)
    (c.tapeA c.headA) (c.tapeB c.headB)).state.val ↔ c.state=gate
  unfold phaseSpliceTable
  rw [dite_eq_left inside]
  dsimp only
  rw [index]
  by_cases hit : c.state=gate
  · rw [ite_eq_left hit]
    change n≤n+(next launch (c.tapeA c.headA) (c.tapeB c.headB)).state.val ↔ _
    exact ⟨fun _=>hit,fun _=>Nat.le_add_right _ _⟩
  · rw [ite_eq_right hit]
    change n≤(old c.state (c.tapeA c.headA) (c.tapeB c.headB)).state.val ↔ _
    exact ⟨fun h=>False.elim ((Nat.not_le_of_lt (old c.state (c.tapeA c.headA) (c.tapeB c.headB)).state.isLt) h),
      fun h=>False.elim (hit h)⟩

/-- Recover old-bank precise first handoff from a genuinely measured
new-bank pre-prefix and its first paid new row. There is no choice of
clock or assigned endpoint: the actual transition equation forces the
old state at the cut and excludes it at every earlier paid prefix. -/
theorem texActualSplicePrefixRecoversFirstGateMaterial {n m a b : Nat}
    (old : Table n a b) (next : Table m a b) (gate : Fin n) (launch : Fin m)
    (seed : Configuration n a b) (cut : Nat) :
    let R:=run old seed
    let Q:=run (phaseSpliceTable old next gate launch) (phaseSpliceOldCfg m seed)
    (∀ t≤cut,Q t=phaseSpliceOldCfg m (R t)) →
    n≤(Q (cut+1)).state.val →
    (∀ t<cut,(R t).state≠gate) ∧ (R cut).state=gate := by
  intro R Q pre cross
  have move (t : Nat) (ht : t≤cut) :
      n≤(Q (t+1)).state.val ↔ (R t).state=gate := by
    change n≤(step (phaseSpliceTable old next gate launch) (Q t)).state.val ↔ _
    rw [pre t ht]
    exact texActualOldSpliceRowEntersNewIffMaterial old next gate launch (R t)
  refine ⟨?_,(move cut (Nat.le_refl _)).1 cross⟩
  intro t ht hit
  have high:=(move t (Nat.le_of_lt ht)).2 hit
  rw [pre (t+1) (by omega)] at high
  change n≤(R (t+1)).state.val at high
  exact (Nat.not_le_of_lt (R (t+1)).state.isLt) high

end TwoTapes.Physical.Preparation
