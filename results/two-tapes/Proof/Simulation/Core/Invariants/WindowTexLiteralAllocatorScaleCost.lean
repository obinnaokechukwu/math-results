module
public import WindowTexShortScaleArithmetic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- In the ordinary literal paper scale the local arithmetic width
fits the short ruler's length. This does not give any physical lease. -/
theorem texLiteralAllocatorOrdinaryArithmeticWidth (s : Nat) (ordinary : 3≤s) :
    texShortScale s≤(2:Nat)^texShortExponent s := by
  by_cases tiny : s<5
  · have alternatives : s=3 ∨ s=4 := by omega
    rcases alternatives with rfl | rfl
    · decide
    · decide
  · let u := texShortScale s
    let f := s.log2/5
    have fit : u≤s := Nat.min_le_left _ _
    have trimmed : u≤2+f := Nat.min_le_right _ _
    have five : f*5≤s := (Nat.div_mul_le_self s.log2 5).trans (Nat.log2_le_self s)
    have simple : u≤s-u+1 := by omega
    have power : s-u+1≤(2:Nat)^(s-u) :=
      Nat.succ_le_of_lt (show s-u<(2:Nat)^(s-u) from Nat.lt_two_pow_self)
    exact simple.trans power

/-- Exact scale factoring, together with a uniform arithmetic
movement allowance which includes the four-unit-child scale s=2.
It bounds actual arithmetic-row travel only after those rows are mounted. -/
theorem texLiteralAllocatorWidthTimesSlots (s : Nat) :
    (2:Nat)^texShortScale s * (2:Nat)^texShortExponent s=(2:Nat)^s ∧
    texShortScale s≤2*((2:Nat)^texShortExponent s) := by
  have scaleLe : texShortScale s≤s := Nat.min_le_left _ _
  refine ⟨?_,?_⟩
  · rw [←Nat.pow_add]
    have clocks : texShortScale s+texShortExponent s=s := by
      unfold texShortExponent
      omega
    rw [clocks]
  · by_cases ordinary : 3≤s
    · have paid := texLiteralAllocatorOrdinaryArithmeticWidth s ordinary
      omega
    · have alternatives : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases alternatives with rfl | rfl | rfl
      · decide
      · decide
      · decide

end TwoTapes.Physical.Preparation
