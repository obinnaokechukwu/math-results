module

public import WindowUnaryEpochRootBArena
public import WindowTexShortScaleArithmetic
import WindowUnaryConsumedScheduleClock

public section

namespace TwoTapes.Physical.Preparation

/-- The exact manuscript header and nonunit scale satisfy the existing
chosen root read/write allocation. This identifies no machine state and
does not assert that any caller supplied, or any controller followed, it. -/
theorem texEpochChosenRootPlacementLease (Bp : Int) (s blocks : Nat)
    (nonunit : 0<s) (enough : 2≤blocks) :
    let L := 2^s
    let m := 2^texShortExponent s
    ShortPlacementBCorridorLease Bp s L m blocks
      (epochBChosenRead Bp blocks L) (epochBChosenRulerWrite Bp s L m blocks) ∧
    (∀ i ≤ s+L, epochBChosenRead Bp blocks L (Bp+Int.ofNat i)) ∧
    (∀ z : Int, epochBChosenRulerWrite Bp s L m blocks z →
      z<Bp+Int.ofNat (shortPlacementChildOffset s L m blocks)-1) := by
  intro L m
  have hFits : s≤L := unaryCountSizeBound s
  have mPos : 0<m := Nat.two_pow_pos _
  have uPos : 0<texShortScale s := by
    unfold texShortScale
    omega
  have eRoom : texShortExponent s+1≤s := by
    unfold texShortExponent
    omega
  have recurse : 2*m≤L := by
    calc
      2*m = 2^(texShortExponent s+1) := by
        change 2*2^texShortExponent s=2^(texShortExponent s+1)
        rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ L := Nat.pow_le_pow_right (by decide : 0<2) eRoom
  obtain ⟨lease,guard⟩ := epochBChosenRootPlacementLayout Bp s L m blocks hFits mPos recurse enough
  have localStart := (shortPlacementGeometry s L m blocks mPos enough).1
  refine ⟨lease,?_,guard⟩
  intro i hi
  apply lease.read i
  unfold shortPlacementLocalStart at localStart
  omega

end TwoTapes.Physical.Preparation
