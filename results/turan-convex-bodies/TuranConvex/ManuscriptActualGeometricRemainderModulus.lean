module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TuranConvex

/-- Uniform small-radius choice for the exact reciprocal-minus-polar
remainder. The two quadratic approximation errors are chosen first;
then the cubic and quartic cross terms are made arbitrarily small on
the same punctured neighborhood. -/
public theorem manuscript_actual_geometric_remainder_modulus
    (ell q ε : ℝ) (hell : 0 ≤ ell) (hq : 0 ≤ q) (hε : 0 < ε) :
    ∃ e > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      ell*t+(q+e)*t^2 ≤ 1/2 ∧
      2*e*t^2 +
      2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)
        +(ell*t)^2*(ell*t+(q+e)*t^2)) ≤ ε*t^2 := by
  let e := ε/4
  have he : 0 < e := div_pos hε (by positivity)
  let C := 2*(2*ell*(q+e)+ell^3)
  let D := 2*((q+e)^2+ell^2*(q+e))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 < ell+q+e+1 := by positivity
  have hS : 0 < C+D+1 := by positivity
  let δA := (1/2)/(ell+q+e+1)
  let δB := (ε/2)/(C+D+1)
  have hδA : 0 < δA := div_pos (by positivity) hP
  have hδB : 0 < δB := div_pos (by positivity) hS
  refine ⟨e,he,min 1 (min δA δB),lt_min zero_lt_one (lt_min hδA hδB),?_⟩
  intro t ht hsmall
  have ht1 : t ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have htm : t < min δA δB := hsmall.trans_le (min_le_right _ _)
  have htA : t < δA := htm.trans_le (min_le_left _ _)
  have htB : t < δB := htm.trans_le (min_le_right _ _)
  have ht2 : t^2 ≤ t := by
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have hA : t*(ell+q+e+1) ≤ 1/2 := ((lt_div_iff₀ hP).mp htA).le
  have hB : t*(C+D+1) ≤ ε/2 := ((lt_div_iff₀ hS).mp htB).le
  constructor
  · calc
      _ ≤ ell*t+(q+e)*t := add_le_add_right
        (mul_le_mul_of_nonneg_left ht2 (add_nonneg hq he.le)) _
      _ = t*(ell+q+e) := by ring
      _ ≤ t*(ell+q+e+1) := mul_le_mul_of_nonneg_left (show ell+q+e ≤ ell+q+e+1 by linarith only) ht
      _ ≤ _ := hA
  · have hCoeff : 2*e+C*t+D*t^2 ≤ ε := by
      calc
        _ ≤ 2*e+C*t+D*t := add_le_add_right (mul_le_mul_of_nonneg_left ht2 hD) _
        _ = 2*e+t*(C+D) := by ring
        _ ≤ 2*e+t*(C+D+1) := add_le_add_right (mul_le_mul_of_nonneg_left (show C+D ≤ C+D+1 by linarith only) ht) _
        _ ≤ 2*e+ε/2 := add_le_add_right hB _
        _ = ε := by dsimp [e]; ring
    calc
      _ = (2*e+C*t+D*t^2)*t^2 := by dsimp [C,D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)

end TuranConvex
