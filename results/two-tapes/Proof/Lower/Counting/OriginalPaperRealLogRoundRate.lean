module

public import OriginalPaperShiftedLogBounds
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

public section
namespace TwoTapes.TrailingInput

private theorem paper_real_four_from_two_two : (2 : ℝ)*2=4 :=
  (show ((2*2 : Nat) : ℝ)=(2 : ℝ)*2 from Nat.cast_mul 2 2).symm

private theorem paper_real_eight_from_four_two : (4 : ℝ)*2=8 :=
  (show ((4*2 : Nat) : ℝ)=(4 : ℝ)*2 from Nat.cast_mul 4 2).symm

/-- The original rational threshold, cast exactly after proving its
denominator nonzero. This is independent of the expected-time law. -/
theorem original_paper_real_expected_ratio_cast (T A : Nat)
    (posA : 0<A) (posE : 0<T.log2.log2) :
    ((mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) : Rat) : ℝ) =
      ((T : ℝ)*((T.log2+1 : Nat) : ℝ)) / (2*(A : ℝ)*(T.log2.log2 : ℝ)) := by
  let den := 2*(A*T.log2.log2)
  have denPos : 0<den := Nat.mul_pos (by decide) (Nat.mul_pos posA posE)
  have nz : (den : ℝ)≠0 := ne_of_gt (Nat.cast_pos.mpr denPos)
  have numerator : ((((T*(T.log2+1) : Nat) : Int)) : ℝ) =
      (T : ℝ)*((T.log2+1 : Nat) : ℝ) := by
    rw [Int.cast_natCast, Nat.cast_mul]
  have denominator : (den : ℝ)=2*(A : ℝ)*(T.log2.log2 : ℝ) := calc
    _ = (2 : ℝ)*((A*T.log2.log2 : Nat) : ℝ) := Nat.cast_mul 2 (A*T.log2.log2)
    _ = _ := by rw [Nat.cast_mul, mul_assoc]
  calc
    _ = ((((T*(T.log2+1) : Nat) : Int)) : ℝ)/(den : ℝ) :=
      Rat.cast_mkRat_of_ne_zero _ nz
    _ = _ := by rw [numerator,denominator]

/-- The literal manuscript rate for the actual external U=T+1, divided
by one fixed positive factor. Identical headline to the earlier T9
scalar statement, with unrelated trace/probability imports excluded. -/
theorem original_paper_real_round_rate_le_floored_ratio
    (T A : Nat) (time : 4≤T) (positiveA : 0<A) :
    originalPaperRealRoundRate (((T+1 : Nat) : ℝ))/(8*(A : ℝ)) ≤
      ((mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) : Rat) : ℝ) := by
  let U : ℝ := ((T+1 : Nat) : ℝ)
  let a : ℝ := (A : ℝ)
  let e : ℝ := (T.log2.log2 : ℝ)
  let d := originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (U+4))
  let n : ℝ := (T : ℝ)*((T.log2+1 : Nat) : ℝ)
  let g := originalPaperRealBaseTwoLog (U+2)
  have H := original_paper_shifted_log_bounds T time
  have S := original_paper_natural_log_envelope T time
  have ap : 0<a := Nat.cast_pos.mpr positiveA
  have dp : 0<d := lt_of_lt_of_le H.discrete_denominator_pos H.denominator_lower
  have nn : 0≤n := mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg (T.log2+1))
  have sn : 0<2*a*e := mul_pos (mul_pos zero_lt_two ap) H.discrete_denominator_pos
  have wn : 0<8*a*d :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (by decide : 0<(8 : Nat))) ap) dp
  have num : U*g ≤ 4*n := calc
    _ ≤ (2*(T : ℝ))*(2*((T.log2+1 : Nat) : ℝ)) :=
      mul_le_mul H.width H.numerator_upper H.numerator_nonneg
        (mul_nonneg (zero_lt_two : (0 : ℝ)<2).le (Nat.cast_nonneg T))
    _ = (2*2)*n := by dsimp only [n]; ac_rfl
    _ = _ := by rw [paper_real_four_from_two_two]
  have compare : U*g/(8*a*d) ≤ n/(2*a*e) := by
    apply (div_le_div_iff₀ wn sn).2
    calc
      _ ≤ (4*n)*(2*a*e) := mul_le_mul_of_nonneg_right num sn.le
      _ = n*((4*2)*a*e) := by ac_rfl
      _ = n*(8*a*e) := by rw [paper_real_eight_from_four_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left H.denominator_lower
          (mul_nonneg (Nat.cast_nonneg 8) ap.le)) nn
  have formula : originalPaperRealRoundRate U/(8*a)=U*g/(8*a*d) := calc
    _ = (U*g/d)/(8*a) :=
      congrArg (fun x : ℝ => x/(8*a)) (original_paper_real_round_rate_unfold U)
    _ = _ := by rw [div_div, mul_comm d (8*a)]
  calc
    _ = U*g/(8*a*d) := formula
    _ ≤ n/(2*a*e) := compare
    _ = _ := (original_paper_real_expected_ratio_cast T A positiveA S.outer_pos).symm

end TwoTapes.TrailingInput
