module
public import TuranConvex.ManuscriptLpTwoResidualQuadratic
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_Lp2_minimal_residual_has_zero_pairing
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : Submodule ℂ (Lp ℂ 2 μ)) (r : Lp ℂ 2 μ)
    (hmin : ∀ u ∈ S, ∀ t : ℝ, ‖r‖ ≤ ‖r - (t : ℂ) • u‖)
    (u : Lp ℂ 2 μ) (hu : u ∈ S) :
    (∫ x, r x * conj (u x) ∂μ) = 0 := by
  let J (g : Lp ℂ 2 μ) : ℂ := ∫ x, r x * conj (g x) ∂μ
  have hre (g : Lp ℂ 2 μ) (hg : g ∈ S) : (J g).re = 0 := by
    apply manuscript_minimum_real_quadratic_linear_zero (‖g‖^2) (J g).re (sq_nonneg ‖g‖)
    intro t
    have ht := (sq_le_sq₀ (norm_nonneg r) (norm_nonneg (r - (t : ℂ) • g))).2
      (hmin g hg t)
    rw [manuscript_complex_Lp2_norm_sq_sub_real_smul r g t] at ht
    change 0 ≤ t^2*‖g‖^2 - (2*t)*(∫ x, r x * conj (g x) ∂μ).re
    linarith only [ht]
  have hI : J (Complex.I • u) = -Complex.I * J u := by
    dsimp only [J]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul Complex.I u] with x hx
    change (Complex.I • u) x = Complex.I * u x at hx
    change r x * conj ((Complex.I • u) x) = -Complex.I * (r x * conj (u x))
    rw [hx, map_mul, Complex.conj_I]
    ac_rfl
  have hi := hre (Complex.I • u) (S.smul_mem Complex.I hu)
  rw [hI] at hi
  have him : (J u).im = 0 := by
    simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, neg_zero, neg_one_mul, zero_mul, zero_sub, neg_neg] using hi
  apply Complex.ext
  · exact hre u hu
  · exact him

end TuranConvex
