module
public import WindowTexShortScaleArithmetic
public import WindowUnaryConsumedScheduleClock
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original physical short exponent, not an independently
chosen arithmetic width. Exact special classes s=1,2 and the ordinary
case u≤m follow from the actual scale formula. -/
theorem texActualSelectedArithmeticScale (s : Nat) (positive : 0<s) :
    let u:=texShortScale s
    let e:=texShortExponent s
    let m:=2^e
    0<u ∧ u≤s ∧ u+e=s ∧
    (e=0 ↔ s=1 ∨ s=2) ∧
    (e=0 → m=1 ∧ u=s) ∧
    (0<e → 2≤u ∧ u≤m) := by
  intro u e m
  have uDef : u=min s (2+s.log2/5) := rfl
  have eDef : e=s-u := rfl
  have lower : 0<u := by rw [uDef]; omega
  have upper : u≤s := by rw [uDef]; exact Nat.min_le_left _ _
  have sum : u+e=s := by omega
  have logBound : s.log2≤s := Nat.log2_le_self s
  have small : e=0 ↔ s=1 ∨ s=2 := by
    constructor
    · intro zero
      by_contra neg
      have atLeast : 3≤s := by omega
      have bound : u≤2+s.log2/5 := by rw [uDef]; exact Nat.min_le_right _ _
      omega
    · intro dis
      rcases dis with h|h
      · change texShortExponent s=0
        rw [h]
        decide
      · change texShortExponent s=0
        rw [h]
        decide
  refine ⟨lower,upper,sum,small,?_,?_⟩
  · intro zero
    exact ⟨show 2^e=1 by rw [zero]; exact Nat.pow_zero 2,by omega⟩
  · intro pos
    have uTwo : 2≤u := by
      have sThree : 3≤s := by
        have n : ¬(s=1 ∨ s=2) := fun h=>(Nat.ne_of_gt pos) (small.mpr h)
        omega
      rw [uDef]
      omega
    refine ⟨uTwo,?_⟩
    by_cases tiny : s≤6
    · have casesS : s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 := by omega
      rcases casesS with h|h|h|h|h|h
      · change texShortScale s≤2^texShortExponent s
        rw [h]
        decide
      · have impossible : ¬ 0<texShortExponent s := by
          rw [h]
          decide
        exact (impossible pos).elim
      · change texShortScale s≤2^texShortExponent s
        rw [h]
        decide
      · change texShortScale s≤2^texShortExponent s
        rw [h]
        decide
      · change texShortScale s≤2^texShortExponent s
        rw [h]
        decide
      · change texShortScale s≤2^texShortExponent s
        rw [h]
        decide
    · have bound : u≤2+s.log2/5 := by rw [uDef]; exact Nat.min_le_right _ _
      have ue : u≤e := by omega
      exact Nat.le_trans ue (unaryCountSizeBound e)

end TwoTapes.Physical.Preparation
