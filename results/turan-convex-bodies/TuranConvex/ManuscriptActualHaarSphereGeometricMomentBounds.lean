module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

/-- Geometric first and square moments on the manuscript's literal
normalized spherical Haar probability, with actual O(t) field bounds. -/
public theorem manuscript_actual_haar_sphere_geometric_moment_bounds
    {d : ℕ}
    (U : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M t : ℝ)
    (hU : Measurable U) (hg : Measurable g)
    (hUb : ∀ θ, |U θ| ≤ B*t) (hgb : ∀ θ, ‖g θ‖ ≤ M*t) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    |∫ θ, U θ ∂σ| ≤ B*t ∧
      0 ≤ ∫ θ, (U θ)^2 ∂σ ∧
      (∫ θ, (U θ)^2 ∂σ) ≤ B^2*t^2 ∧
      0 ≤ ∫ θ, ‖g θ‖^2 ∂σ ∧
      (∫ θ, ‖g θ‖^2 ∂σ) ≤ M^2*t^2 := by
  intro E μ ν σ
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have hνf : ν univ ≠ ∞ := (measure_lt_top ν univ).ne
  have hσ : σ univ = 1 := by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν0 hνf]
  have : IsProbabilityMeasure σ := ⟨hσ⟩
  have hUi : Integrable U σ := Integrable.of_bound hU.aestronglyMeasurable (B*t)
    (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hUb θ)
  have hU₂i : Integrable (fun θ => (U θ)^2) σ := Integrable.of_bound
    (hU.pow_const 2).aestronglyMeasurable (B^2*t^2) (Eventually.of_forall fun θ => by
      change ‖(U θ)^2‖ ≤ B^2*t^2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      have h := pow_le_pow_left₀ (abs_nonneg (U θ)) (hUb θ) 2
      simpa only [sq_abs] using h)
  have hg₂i : Integrable (fun θ => ‖g θ‖^2) σ := Integrable.of_bound
    (hg.norm.pow_const 2).aestronglyMeasurable (M^2*t^2) (Eventually.of_forall fun θ => by
      change ‖‖g θ‖^2‖ ≤ M^2*t^2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgb θ) 2)
  have hnorm := norm_integral_le_integral_norm U (μ := σ)
  have hle := integral_mono_ae hUi.norm (integrable_const (B*t)) (Eventually.of_forall fun θ =>
    by simpa only [Real.norm_eq_abs] using hUb θ)
  rw [integral_const,probReal_univ,one_smul] at hle
  refine ⟨by simpa only [Real.norm_eq_abs] using hnorm.trans hle,
    integral_nonneg (fun θ => sq_nonneg (U θ)), ?_,
    integral_nonneg (fun θ => sq_nonneg ‖g θ‖), ?_⟩
  · have hh := integral_mono hU₂i (integrable_const (B^2*t^2)) (fun θ => by
      rw [← mul_pow]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (U θ)) (hUb θ) 2)
    rwa [integral_const,probReal_univ,one_smul] at hh
  · have hh := integral_mono hg₂i (integrable_const (M^2*t^2)) (fun θ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgb θ) 2)
    rwa [integral_const,probReal_univ,one_smul] at hh

end TuranConvex
