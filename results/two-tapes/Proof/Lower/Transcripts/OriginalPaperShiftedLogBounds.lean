module

public import OriginalPaperNaturalLogEnvelope
public import OriginalPaperBaseTwoLogScalars
import Mathlib.Data.Nat.Cast.Order.Ring

public section
namespace TwoTapes.TrailingInput

private theorem original_paper_two_pow_cast (k : Nat) :
    (((2 : Nat)^k : Nat) : ℝ) = (2 : ℝ)^k :=
  Nat.cast_pow 2 k

theorem original_paper_base_two_natural_bounds (n : Nat) (positive : 0<n) :
    (n.log2 : ℝ) ≤ originalPaperRealBaseTwoLog (n : ℝ) ∧
      originalPaperRealBaseTwoLog (n : ℝ) < ((n.log2+1 : Nat) : ℝ) := by
  obtain ⟨lo,hi⟩ := original_paper_log2_nat_power_bounds n positive
  have rn : (0 : ℝ)<(n : ℝ) := Nat.cast_pos.mpr positive
  have lo' : (2 : ℝ)^n.log2 ≤ (n : ℝ) := by
    rw [← original_paper_two_pow_cast n.log2]
    exact Nat.cast_le.mpr lo
  have hi' : (n : ℝ) < (2 : ℝ)^(n.log2+1) := by
    rw [← original_paper_two_pow_cast (n.log2+1)]
    exact Nat.cast_lt.mpr hi
  have lb := original_paper_base_two_log_mono
    (pow_pos (zero_lt_two : (0 : ℝ)<2) _) lo'
  have ub := original_paper_base_two_log_strict rn hi'
  rw [original_paper_base_two_log_pow] at lb ub
  exact ⟨lb,ub⟩

/-- All real components are for U=T+1. The denominator retains
the literal nested (U+4) shift. No probability or runtime import. -/
structure OriginalPaperShiftedLogBounds (T : Nat) : Prop where
  width : ((T+1 : Nat) : ℝ) ≤ 2*(T : ℝ)
  numerator_nonneg :
    0 ≤ originalPaperRealBaseTwoLog (((T+1 : Nat) : ℝ)+2)
  numerator_upper :
    originalPaperRealBaseTwoLog (((T+1 : Nat) : ℝ)+2) ≤ 2*((T.log2+1 : Nat) : ℝ)
  discrete_denominator_pos : (0 : ℝ)<(T.log2.log2 : ℝ)
  denominator_lower :
    (T.log2.log2 : ℝ) ≤
      originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (((T+1 : Nat) : ℝ)+4))

theorem original_paper_shifted_log_bounds (T : Nat) (large : 4≤T) :
    OriginalPaperShiftedLogBounds T := by
  let U : ℝ := ((T+1 : Nat) : ℝ)
  let L := T.log2
  have H := original_paper_natural_log_envelope T large
  have tp : (0 : ℝ)<(T : ℝ) := Nat.cast_pos.mpr H.time_pos
  have plus2 : ((T+1+2 : Nat) : ℝ)=U+2 := Nat.cast_add (T+1) 2
  have plus4 : ((T+1+4 : Nat) : ℝ)=U+4 := Nat.cast_add (T+1) 4
  have weight : ((2*T : Nat) : ℝ)=2*(T : ℝ) := Nat.cast_mul 2 T
  have twoL : ((2*(L+1) : Nat) : ℝ)=2*((L+1 : Nat) : ℝ) := Nat.cast_mul 2 (L+1)
  have nonnegArg : (1 : ℝ)≤U+2 := by
    rw [← plus2]
    exact Nat.one_le_cast.mpr H.numerator_one
  have upperArg : U+2 < (2 : ℝ)^(L+2) := by
    rw [← plus2, ← original_paper_two_pow_cast (L+2)]
    exact Nat.cast_lt.mpr H.numerator_dyadic
  have upper0 := original_paper_base_two_log_strict
    (lt_of_lt_of_le zero_lt_one nonnegArg) upperArg
  rw [original_paper_base_two_log_pow] at upper0
  have upper1 : ((L+2 : Nat) : ℝ) ≤ 2*((L+1 : Nat) : ℝ) := by
    rw [← twoL]
    exact Nat.cast_le.mpr H.dyadic_width
  have denomArg : (L : ℝ)≤originalPaperRealBaseTwoLog (U+4) := calc
    _ ≤ originalPaperRealBaseTwoLog (T : ℝ) := (original_paper_base_two_natural_bounds T H.time_pos).1
    _ ≤ _ := original_paper_base_two_log_mono tp (by
      rw [← plus4]
      exact Nat.cast_le.mpr H.denominator_shift)
  have dl : (L.log2 : ℝ) ≤
      originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog (U+4)) := calc
    _ ≤ originalPaperRealBaseTwoLog (L : ℝ) := (original_paper_base_two_natural_bounds L H.inner_pos).1
    _ ≤ _ := original_paper_base_two_log_mono (Nat.cast_pos.mpr H.inner_pos) denomArg
  have w : U≤2*(T : ℝ) := calc
    U ≤ ((2*T : Nat) : ℝ) := Nat.cast_le.mpr H.time_width
    _ = _ := weight
  exact ⟨w,original_paper_base_two_log_nonneg nonnegArg,
    le_trans upper0.le upper1,Nat.cast_pos.mpr H.outer_pos,dl⟩

end TwoTapes.TrailingInput
