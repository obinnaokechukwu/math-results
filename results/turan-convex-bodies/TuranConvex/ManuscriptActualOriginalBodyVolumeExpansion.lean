module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TuranConvex.ManuscriptActualOriginalBodyNormalizedVolume

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

/-- Integrating the actual physical power expansion on the true K and
literal normalized spherical Haar measure. No supplied cone identity,
no supplied measurable radial selector, no artificial body. -/
public theorem manuscript_actual_original_body_volume_expansion
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty)
    (U : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M ε : ℝ) (hU : Measurable U) (hg : Measurable g)
    (hUb : ∀ θ, |U θ| ≤ B) (hgb : ∀ θ, ‖g θ‖ ≤ M) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := (d+1 : ℕ)
    (∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
      (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K ↔ r ≤ ρ)) ∧
        |ρ^(d+1) -
          (1+D*U θ+(D*(D-1)/2)*(U θ)^2-(D/2)*‖g θ‖^2)| ≤ ε) →
    |μ.real K / μ.real (closedBall (0:E) 1) -
      (1+D*(∫ θ, U θ ∂σ)+(D*(D-1)/2)*(∫ θ,(U θ)^2 ∂σ)
        -(D/2)*(∫ θ,‖g θ‖^2 ∂σ))| ≤ ε := by
  intro E μ σ D
  let a : ℝ := D*(D-1)/2
  let b : ℝ := D/2
  let U₂ := fun θ => (U θ)^2
  let g₂ := fun θ => ‖g θ‖^2
  let P := fun θ => 1+D*U θ+a*U₂ θ-b*g₂ θ
  let R : sphere (0:E) 1 → ℝ := fun θ => (gauge K (θ:E))⁻¹
  change (∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
      (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K ↔ r ≤ ρ)) ∧
      |ρ^(d+1)-P θ| ≤ ε) →
    |μ.real K / μ.real (closedBall (0:E) 1) -
      (1+D*(∫ θ, U θ ∂σ)+a*(∫ θ,U₂ θ ∂σ)-b*(∫ θ,g₂ θ ∂σ))| ≤ ε
  intro hPower
  obtain ⟨hσ,_,_,hvol,_,hRC,_,hUnique⟩ :=
    manuscript_actual_original_body_normalized_volume K hK hc hSym hInterior
  have : IsProbabilityMeasure σ := ⟨hσ⟩
  have hErr (θ : sphere (0:E) 1) : |(R θ)^(d+1)-P θ| ≤ ε := by
    obtain ⟨ρ,hρ,hE⟩ := hPower θ
    have hEq : ρ = R θ := hUnique θ ρ hρ
    simpa only [hEq] using hE
  have hUi : Integrable U σ := Integrable.of_bound hU.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hUb θ)
  have hU₂i : Integrable U₂ σ := Integrable.of_bound
    (hU.pow_const 2).aestronglyMeasurable (B^2) (Filter.Eventually.of_forall fun θ => by
      change ‖(U θ)^2‖ ≤ B^2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (abs_nonneg (U θ)) (hUb θ) 2
      simpa only [sq_abs] using h)
  have hg₂i : Integrable g₂ σ := Integrable.of_bound
    (hg.norm.pow_const 2).aestronglyMeasurable (M^2) (Filter.Eventually.of_forall fun θ => by
      change ‖‖g θ‖^2‖ ≤ M^2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgb θ) 2)
  have h₁ : Integrable (fun θ => 1+D*U θ) σ :=
    (integrable_const (1:ℝ)).add (hUi.const_mul D)
  have h₂ : Integrable (fun θ => 1+D*U θ+a*U₂ θ) σ :=
    h₁.add (hU₂i.const_mul a)
  have hPi : Integrable P σ := h₂.sub (hg₂i.const_mul b)
  have hPint : (∫ θ, P θ ∂σ) =
      1+D*(∫ θ,U θ ∂σ)+a*(∫ θ,U₂ θ ∂σ)-b*(∫ θ,g₂ θ ∂σ) := by
    calc
      _ = (∫ θ, 1+D*U θ+a*U₂ θ ∂σ) - ∫ θ, b*g₂ θ ∂σ :=
        integral_sub h₂ (hg₂i.const_mul b)
      _ = ((∫ θ, 1+D*U θ ∂σ) + ∫ θ, a*U₂ θ ∂σ) - ∫ θ, b*g₂ θ ∂σ := by
        rw [integral_add h₁ (hU₂i.const_mul a)]
      _ = _ := by
        rw [integral_add (integrable_const (1:ℝ)) (hUi.const_mul D)]
        simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  let W := fun θ => (R θ)^(d+1)
  let z := fun θ => W θ-P θ
  have hzMeas : AEStronglyMeasurable z σ :=
    (hRC.measurable.pow_const _).aestronglyMeasurable.sub hPi.aestronglyMeasurable
  have hzBound : ∀ᵐ θ ∂σ, ‖z θ‖ ≤ ε :=
    Filter.Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hErr θ
  have hzi : Integrable z σ := Integrable.of_bound hzMeas ε hzBound
  have hW : Integrable W σ := by
    have hEq : z + P = W := by
      funext θ
      change (W θ - P θ) + P θ = W θ
      exact sub_add_cancel _ _
    rw [← hEq]
    exact hzi.add hPi
  have hvolW : μ.real K / μ.real (closedBall (0:E) 1) = ∫ θ, W θ ∂σ := hvol
  rw [hvolW,←hPint,←integral_sub hW hPi]
  have hnorm := norm_integral_le_integral_norm z (μ := σ)
  have hle := integral_mono_ae hzi.norm (integrable_const ε) hzBound
  rw [integral_const,probReal_univ,one_smul] at hle
  simpa only [Real.norm_eq_abs] using hnorm.trans hle

end TuranConvex
