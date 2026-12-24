module
public import TuranConvex.ManuscriptRadialPolynomialHilbertCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory Metric
open scoped ENNReal

namespace TuranConvex

/-- Squared norm on the actual restricted-volume polynomial class. This uses neither
the L² inner-product instance nor an assumed spectral isometry. -/
public theorem manuscript_radial_polynomial_L2_norm_sq_eq_physical_integral
    {d r : ℕ} (a : EuclideanSpace ℝ (Fin (r+1))) :
    ‖manuscriptRadialPolynomialL2 (d := d) a‖ ^ 2 =
    ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      (manuscriptRadialPolynomial a x)^2 := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := (volume : Measure E).restrict (closedBall 0 1)
  let f := manuscriptRadialPolynomialL2 (d := d) a
  let q : E → ℝ := manuscriptRadialPolynomial a
  change ‖f‖ ^ 2 = ∫ x, (q x)^2 ∂μ
  have hf : AEStronglyMeasurable (f : E → ℝ) μ := (Lp.memLp f).aestronglyMeasurable
  have hEq : (f : E → ℝ) =ᵐ[μ] q := manuscript_radial_polynomial_L2_ae a
  have hp : ((2 : NNReal) : ℝ≥0∞) = 2 := by norm_num
  have hp' : ((2 : NNReal) : ℝ) = (2 : ℝ) := by norm_num
  have hPow (z : ℝ≥0∞) : z ^ (2 : ℝ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using (ENNReal.rpow_natCast z 2)
  have hL := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) hf
  rw [hp, hp'] at hL
  simp only [hPow] at hL
  rw [Lp.norm_def, ← ENNReal.toReal_pow, hL]
  have hNonneg : (0 : E → ℝ) ≤ᵐ[μ] fun x => (q x)^2 :=
    ae_of_all _ fun x => sq_nonneg (q x)
  have hMeas : AEStronglyMeasurable (fun x => (q x)^2) μ :=
    (hf.congr hEq).pow _
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [hEq] with x hx
  rw [hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (q x)), Real.norm_eq_abs, sq_abs]

end TuranConvex
