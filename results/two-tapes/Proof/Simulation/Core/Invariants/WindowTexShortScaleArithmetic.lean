module

public import WindowUnaryHalfDepth

@[expose] public section

namespace TwoTapes.Physical.Preparation

def texShortScale (s : Nat) : Nat := min s (2 + s.log2/5)
def texShortExponent (s : Nat) : Nat := s - texShortScale s

theorem unary_halving_depth_eq_log2 (s : Nat) (positive : 0 < s) :
    unaryHalvingDepth s = s.log2 :=
  ((Nat.log2_eq_iff (Nat.ne_of_gt positive)).mpr (unaryHalvingDepthDyadic s positive)).symm

/-- The existing physical loop pays only floor(log₂s/5) trims.
Two additional saturated decrements are exactly the manuscript exponent. -/
theorem tex_short_exponent_eq_remaining_minus_two (s : Nat) (positive : 0 < s) :
    texShortExponent s = (s - unaryShortScale s) - 2 := by
  unfold texShortExponent texShortScale unaryShortScale
  rw [unary_halving_depth_eq_log2 s positive]
  omega

def extraTrimClock (m : Nat) : Nat :=
  if m ≤ 1 then 1 else 2*m + (if m=2 then 1 else 2*(m-1))

theorem extra_trim_clock_linear (m : Nat) (positive : 0 < m) :
    extraTrimClock m ≤ 4*m := by
  unfold extraTrimClock
  split
  · omega
  · split <;> omega

theorem tex_short_controls :
    (texShortScale 1, texShortExponent 1, 2^texShortExponent 1) = (1,0,1) ∧
    (texShortScale 2, texShortExponent 2, 2^texShortExponent 2) = (2,0,1) ∧
    (texShortScale 3, texShortExponent 3, 2^texShortExponent 3) = (2,1,2) ∧
    (texShortScale 31, texShortExponent 31) = (2,29) ∧
    (texShortScale 32, texShortExponent 32) = (3,29) := by decide

end TwoTapes.Physical.Preparation
