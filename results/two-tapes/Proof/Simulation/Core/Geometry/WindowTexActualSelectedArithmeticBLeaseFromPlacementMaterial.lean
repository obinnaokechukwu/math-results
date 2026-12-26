module
public import WindowTexActualSelectedArithmeticScaleMaterial
public import WindowTexActualSelectedArithmeticReverseMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual arithmetic writer's B cells are in the real placement
lease. Ordinary writes are within the deposited short component.
In the unique s=2/m=1 exception the preceding Bc−3 cell is in the
actual traversed corridor; its arithmetic-write permission is
separately required, never inferred from mere ownership. -/
theorem texActualSelectedArithmeticBLeaseFromPlacement (s k : Nat) (positive : 0<s)
    (Bp : Int) (ownsB scratchB arithB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let p:=(k+1)*m
    let offset:=4*L+1+(p-1)
    let B0:=Bp+Int.ofNat offset
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let high:=Bc-2
    (∀ i≤offset,ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress high i)) →
    (∀ i<u,ownsB (texSelectedArithReverseAddress high i) ∧ arithB (texSelectedArithReverseAddress high i)) ∧
    (∀ i<u,i<m→scratchB (texSelectedArithReverseAddress high i)) ∧
    high=B0+Int.ofNat (m-1) := by
  intro L e m u p offset B0 Bc high corridor deposit author
  obtain ⟨_,_,_,small,smallFields,ordinaryFields⟩ := texActualSelectedArithmeticScale s positive
  have mp : 0<m := Nat.two_pow_pos e
  have pp : 0<p := Nat.mul_pos (by omega) mp
  have uBound : u≤m+1 := by
    by_cases zero : e=0
    · obtain ⟨hm,hu⟩ := smallFields zero
      rcases small.mp zero with one|two
      · omega
      · omega
    · have h := (ordinaryFields (Nat.pos_of_ne_zero zero)).2
      change u≤m at h
      omega
  have prod : (k+2)*m=p+m := by
    change (k+2)*m=(k+1)*m+m
    rw [show k+2=(k+1)+1 by omega,Nat.add_mul,Nat.one_mul]
  have highEq : high=B0+Int.ofNat (m-1) := by
    change Bp+Int.ofNat (4*L+1+(k+2)*m)-2=
      Bp+Int.ofNat (4*L+1+(p-1))+Int.ofNat (m-1)
    rw [prod]
    simp only [Int.ofNat_eq_natCast]
    omega
  have inside (i : Nat) (hi : i<m) :
      texSelectedArithReverseAddress high i=B0+Int.ofNat (m-1-i) := by
    rw [highEq]
    unfold texSelectedArithReverseAddress
    simp only [Int.ofNat_eq_natCast]
    omega
  have before : texSelectedArithReverseAddress high m=Bp+Int.ofNat (offset-1) := by
    rw [highEq]
    unfold texSelectedArithReverseAddress
    change Bp+Int.ofNat offset+Int.ofNat (m-1)-Int.ofNat m=Bp+Int.ofNat (offset-1)
    have pos : 0<offset := by unfold offset; omega
    simp only [Int.ofNat_eq_natCast]
    omega
  refine ⟨?_,?_,highEq⟩
  · intro i hi
    refine ⟨?_,author i hi⟩
    by_cases good : i<m
    · rw [inside i good]
      exact (deposit (m-1-i) (by omega)).1
    · have eq : i=m := by omega
      rw [eq,before]
      exact corridor (offset-1) (Nat.sub_le _ _)
  · intro i _ hi
    rw [inside i hi]
    exact (deposit (m-1-i) (by omega)).2

end TwoTapes.Physical.Preparation
