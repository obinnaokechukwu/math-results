module
public import TuranConvex.ManuscriptPwsAxisLiftNormBounds

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_chart_carrier_oriented_growth
    {d : ℕ} (A : (Fin d → ℂ) → ℂ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (e : Fin d) (x : Fin d → ℝ) {C t : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hTube : ∀ (x y : EuclideanSpace ℝ (Fin d)),
      let z : Fin d → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖A z‖ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖) :
    ‖A (manuscript_pws_complex_chart_inverse b
      (manuscript_pws_axis_shift e x t))‖ ≤
      (C * (1+t+∑ j, |x j|)) * Real.exp t := by
  let z := manuscript_pws_complex_chart_inverse b (manuscript_pws_axis_shift e x t)
  let re : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (z j).re)
  let im : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (z j).im)
  have hZ : (fun j : Fin d => (re j : ℂ) + Complex.I * (im j : ℂ)) = z := by
    funext j
    change (((z j).re : ℝ) : ℂ) + Complex.I * (((z j).im : ℝ) : ℂ) = z j
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (z j)
  have H := hTube re im
  dsimp only at H
  rw [hZ] at H
  obtain ⟨hIm, hZnorm⟩ := manuscript_pws_axis_lift_norm_bounds b e x ht
  change ‖im‖ = t at hIm
  change ‖z‖ ≤ t + ∑ j, |x j| at hZnorm
  rw [hIm] at H
  refine H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC)
    (Real.exp_nonneg t))
  calc
    1 + ‖z‖ ≤ 1 + (t + ∑ j, |x j|) := add_le_add_right hZnorm 1
    _ = _ := (add_assoc _ _ _).symm

end TuranConvex
