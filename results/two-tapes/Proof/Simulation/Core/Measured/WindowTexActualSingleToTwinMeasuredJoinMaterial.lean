module
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualFixedLaneSeedZeroFromPhysicalMaterial {q u a b : Nat}
    (qp : 0<q) (c : Configuration u a b) (n : Nat) :
    phaseSpliceView (⟨0,Nat.mul_pos qp (Nat.succ_pos n)⟩ : Fin (q*(n+1))) c=
      texActualFixedLanePrefixSeedMaterial (phaseSpliceView (⟨0,qp⟩ : Fin q) c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [texActualFixedLanePrefixSeedMaterial,←ih]
    rfl

/-- Exact actual old first terminal followed by a fixed tail
with two possible true first exits. Both are excluded on
every earlier paid prefix. No independently selected tail
physical image or arbitrary clock is introduced. -/
theorem texActualSingleToTwinMeasuredJoinMaterial {u v a b : Nat}
    (old : Table u a b) (next : Table v a b)
    (c out : Configuration u a b) (launch stop₁ stop₂ : Fin v)
    (d n : Nat) (np : 0<n) (ownsA ownsB : Int → Prop)
    (first : TexOriginalMeasuredWriteBank old c d out ownsA ownsB)
    (hit : (run next (phaseSpliceView launch out) n).state=stop₁ ∨
      (run next (phaseSpliceView launch out) n).state=stop₂)
    (earlier : ∀ t<n,(run next (phaseSpliceView launch out) t).state≠stop₁ ∧
      (run next (phaseSpliceView launch out) t).state≠stop₂)
    (visits : ∀ t≤n,ownsA (run next (phaseSpliceView launch out) t).headA ∧
      ownsB (run next (phaseSpliceView launch out) t).headB) :
    let R:=run (phaseSpliceTable old next out.state launch) (phaseSpliceOldCfg v c)
    let y:=R (d+n)
    (∀ t<d+n,(R t).state≠phaseSpliceNewMode u stop₁ ∧ (R t).state≠phaseSpliceNewMode u stop₂) ∧
    y=phaseSpliceNewCfg u (run next (phaseSpliceView launch out) n) ∧
    (y.state=phaseSpliceNewMode u stop₁ ∨ y.state=phaseSpliceNewMode u stop₂) ∧
    ∀ t≤d+n,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R y
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst old next out.state launch c d
    (congrArg Configuration.state first.atStop) first.first
  have beforeExact (t : Nat) (ht : t≤d) : R t=phaseSpliceOldCfg v (run old c t) := pre t ht
  have lifted (i : Nat) (ip : 0<i) : R (d+i)=phaseSpliceNewCfg u (run next (phaseSpliceView launch out) i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega,first.atStop] at h
    exact h
  have reached : y=phaseSpliceNewCfg u (run next (phaseSpliceView launch out) n) := lifted n np
  refine ⟨?_,reached,?_,?_⟩
  · intro t ht
    by_cases before:t≤d
    · rw [beforeExact t before]
      have none (stop : Fin v) : (phaseSpliceOldCfg v (run old c t)).state≠phaseSpliceNewMode u stop := by
        intro eq
        have val:=congrArg Fin.val eq
        change (run old c t).state.val=u+stop.val at val
        have lim:=(run old c t).state.isLt
        omega
      exact ⟨none stop₁,none stop₂⟩
    · let i:=t-d
      have clock:d+i=t:=by dsimp [i]; omega
      have after:=lifted i (by dsimp [i]; omega)
      rw [clock] at after
      rw [after]
      have il:i<n:=by dsimp [i]; omega
      constructor
      · intro eq
        exact (earlier i il).1 (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
      · intro eq
        exact (earlier i il).2 (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · rw [reached]
    exact hit.elim (fun eq=>Or.inl (congrArg (phaseSpliceNewMode u) eq))
      (fun eq=>Or.inr (congrArg (phaseSpliceNewMode u) eq))
  · intro t ht
    by_cases before:t≤d
    · rw [beforeExact t before]; exact first.visits t before
    · let i:=t-d
      have clock:d+i=t:=by dsimp [i]; omega
      have after:=lifted i (by dsimp [i]; omega)
      rw [clock] at after
      rw [after]
      exact visits i (by dsimp [i]; omega)

end TwoTapes.Physical.Preparation
