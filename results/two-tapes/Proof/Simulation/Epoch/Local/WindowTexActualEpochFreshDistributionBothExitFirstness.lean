module
public import WindowTexActualEpochFreshDistributionStart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Both actual fresh exit rows are genuine terminal states until
the following assignment bank is mounted. This lets the same
fixed multi-gate table exclude the wrong branch as well as the
selected first terminal. -/
theorem texEpochFreshDistributionStickyExit {a b : Nat}
    (sentinel pref lo hi : Fin a→Bool) (reverse : Bool) (gate : Fin 17)
    (g : gate=2 ∨ gate=16) (x : Fin a) (y : Fin b) :
    (texEpochFreshDistributionStartTable sentinel pref lo hi reverse gate x y).state=gate := by
  rcases g with h|h
  · subst gate
    rfl
  · subst gate
    rfl

private theorem texEpochFreshDistributionStickyRun {a b q : Nat}
    (T : Table q a b) (gate : Fin q) (hold : ∀ x y,(T gate x y).state=gate)
    (c : Configuration q a b) (i t : Nat) (hi : i≤t)
    (hit : (run T c i).state=gate) : (run T c t).state=gate := by
  induction t with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact hit
  | succ t ih =>
    by_cases eq : i=t+1
    · subst i
      exact hit
    · have prior:=ih (by omega)
      let v:=run T c t
      change (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).state=gate
      rw [prior]
      exact hold _ _

theorem texEpochFreshDistributionBothExitFirstness {a b : Nat}
    (sentinel pref lo hi : Fin a→Bool) (reverse : Bool) (c : Configuration 17 a b)
    (paid : Nat) (endMode : Fin 17)
    (_selected : endMode=2 ∨ endMode=16)
    (hit : (run (texEpochFreshDistributionStartTable sentinel pref lo hi reverse) c paid).state=endMode)
    (first : ∀ t<paid,(run (texEpochFreshDistributionStartTable sentinel pref lo hi reverse) c t).state≠endMode) :
    ∀ t<paid,(run (texEpochFreshDistributionStartTable sentinel pref lo hi reverse) c t).state≠2 ∧
      (run (texEpochFreshDistributionStartTable sentinel pref lo hi reverse) c t).state≠16 := by
  intro t ht
  let T:=texEpochFreshDistributionStartTable (b:=b) sentinel pref lo hi reverse
  have no (gate : Fin 17) (g : gate=2∨gate=16) (bad : (run T c t).state=gate) : False := by
    have final:=texEpochFreshDistributionStickyRun T gate
      (texEpochFreshDistributionStickyExit sentinel pref lo hi reverse gate g) c t paid ht.le bad
    have eq : gate=endMode := final.symm.trans hit
    exact first t ht (bad.trans eq)
  exact ⟨no 2 (Or.inl rfl),no 16 (Or.inr rfl)⟩

end TwoTapes.Physical.Preparation
