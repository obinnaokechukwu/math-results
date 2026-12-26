module
public import WindowTexActualEitherTerminalSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Physical measured pair with either old terminal. The real
old reached image is used for the tail, no separately supplied
next configuration. Exact paid tail-write ownership survives
the same splice including its first (old-terminal) input row. -/
theorem texActualEitherTerminalMeasuredJoinGrantMaterial {u v a b : Nat}
    (old : Table u a b) (next : Table v a b)
    (g₁ g₂ : Fin u) (launch stop : Fin v)
    (c : Configuration u a b) (d n : Nat) (np : 0<n)
    (ownsA ownsB writesB : Int → Prop)
    (hit : (run old c d).state=g₁ ∨ (run old c d).state=g₂)
    (earlier : ∀ t<d,(run old c t).state≠g₁ ∧ (run old c t).state≠g₂)
    (oldVisits : ∀ t≤d,ownsA (run old c t).headA ∧ ownsB (run old c t).headB)
    (nextEarly : ∀ t<n,(run next (phaseSpliceView launch (run old c d)) t).state≠stop)
    (nextVisits : ∀ t≤n,ownsA (run next (phaseSpliceView launch (run old c d)) t).headA ∧
      ownsB (run next (phaseSpliceView launch (run old c d)) t).headB)
    (nextGrant : ∀ t<n,writesB (run next (phaseSpliceView launch (run old c d)) t).headB) :
    let x:=phaseSpliceView launch (run old c d)
    let R:=run (texActualEitherTerminalSpliceMaterial old next g₁ g₂ launch) (phaseSpliceOldCfg v c)
    (∀ t<d+n,(R t).state≠phaseSpliceNewMode u stop) ∧
    R (d+n)=phaseSpliceNewCfg u (run next x n) ∧
    (∀ t≤d+n,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    ∀ t<n,writesB (R (d+t)).headB := by
  intro x R
  obtain ⟨pre,post⟩:=texActualEitherTerminalSpliceAtFirstMaterial old next g₁ g₂ launch c d hit earlier
  have lifted (i : Nat) (ip : 0<i) : R (d+i)=phaseSpliceNewCfg u (run next x i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have beforeExact (t : Nat) (ht : t≤d) : R t=phaseSpliceOldCfg v (run old c t) := pre t ht
  refine ⟨?_,lifted n np,?_,?_⟩
  · intro t ht eq
    by_cases before : t≤d
    · rw [beforeExact t before] at eq
      have h:=congrArg Fin.val eq
      change (run old c t).state.val=u+stop.val at h
      have lim:=(run old c t).state.isLt
      omega
    · let i:=t-d
      have clock:d+i=t:=by dsimp [i]; omega
      have reached:=lifted i (by dsimp [i]; omega)
      rw [clock] at reached
      rw [reached] at eq
      exact nextEarly i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · intro t ht
    by_cases before : t≤d
    · rw [beforeExact t before]; exact oldVisits t before
    · let i:=t-d
      have clock:d+i=t:=by dsimp [i]; omega
      have reached:=lifted i (by dsimp [i]; omega)
      rw [clock] at reached
      rw [reached]
      exact nextVisits i (by dsimp [i]; omega)
  · intro t ht
    by_cases zero:t=0
    · subst t
      rw [Nat.add_zero,beforeExact d le_rfl]
      exact nextGrant 0 np
    · rw [lifted t (Nat.pos_of_ne_zero zero)]
      exact nextGrant t ht

end TwoTapes.Physical.Preparation
