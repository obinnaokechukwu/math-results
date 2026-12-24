module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

public section

open MeasureTheory Filter
open scoped Topology

namespace TuranConvex

/-- Exact change of scale on actual Euclidean Lebesgue measure. The
normalizing exponent is the physical dimension. -/
theorem compareShapeVariation_literalKernel_dilation
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (a : ℝ) (ha : 0 < a) :
    (∫ x, ((a^d)⁻¹ * φ (a⁻¹ • x)) • g x) =
      ∫ y, φ y • g (a • y) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let P (x : E) := φ (a⁻¹ • x) • g x
  have haD : 0 < a^d := pow_pos ha d
  have hscale : (∫ x : E, P (a • x) ∂μ) = (a^d)⁻¹ • ∫ x, P x ∂μ := by
    calc
      _ = ∫ x, P x ∂Measure.map (fun x : E => a • x) μ :=
        (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.2 ha.ne').unit).toMeasurableEquiv P).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul μ ha.ne', finrank_euclideanSpace_fin, integral_smul_measure,
          abs_of_pos (inv_pos.mpr haD), ENNReal.toReal_ofReal (inv_nonneg.mpr haD.le)]
  calc
    (∫ x : E, ((a^d)⁻¹ * φ (a⁻¹ • x)) • g x) = (a^d)⁻¹ • ∫ x, P x := by
      simp only [P, mul_smul, integral_smul]
    _ = ∫ x, P (a • x) := hscale.symm
    _ = ∫ x, φ x • g (a • x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [P]
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

/-- Direct dominated convergence for a normalized physical kernel.
This rederives the needed small approximate-identity result without importing
PeakFunction, Gaussian Fourier, or Plancherel. -/
theorem compareShapeVariation_literalKernel_approxIdentity
    {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : Integrable φ) (hnon : ∀ x, 0 ≤ φ x) (hmass : (∫ x, φ x) = 1)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (hg : StronglyMeasurable g)
    (hg0 : ContinuousAt g 0) (B : ℝ) (hB : ∀ x, ‖g x‖ ≤ B)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (((a n)^d)⁻¹ * φ ((a n)⁻¹ • x)) • g x)
      atTop (𝓝 (g 0)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlim : Tendsto (fun n => ∫ x : E, φ x • g (a n • x)) atTop
      (𝓝 (∫ x : E, φ x • g 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => φ x * B) ?_
      (hφ.mul_const B) ?_ ?_
    · intro n
      have hs : Continuous (fun x : E => a n • x) := continuous_const_smul (T := E) (a n)
      exact hφ.aestronglyMeasurable.smul (hg.comp_measurable hs.measurable).aestronglyMeasurable
    · intro n
      filter_upwards [] with x
      rw [norm_smul, Real.norm_of_nonneg (hnon x)]
      exact mul_le_mul_of_nonneg_left (hB (a n • x)) (hnon x)
    · filter_upwards [] with x
      have hx : Tendsto (fun n => a n • x) atTop (𝓝 (0 : E)) := by
        simpa only [zero_smul] using ha0.smul (tendsto_const_nhds (x := x))
      exact tendsto_const_nhds.smul ((show Tendsto g (𝓝 (0 : E)) (𝓝 (g 0)) from hg0).comp hx)
  rw [integral_smul_const, hmass, one_smul] at hlim
  exact hlim.congr' (Eventually.of_forall fun n => (compareShapeVariation_literalKernel_dilation φ g (a n) (ha n)).symm)

end TuranConvex
