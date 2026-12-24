module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalPolarVolumeAndWeightMass

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace TuranConvex

/-- Integrating the actual reciprocal support Taylor expansion on the
literal polar of the original K and normalized Haar.toSphere. -/
public theorem manuscript_actual_original_polar_volume_expansion
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty)
    (B ε : ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := (d+1 : ℕ)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let U : sphere (0:E) 1 → ℝ := fun θ => H (θ:E)-1
    let P : Set E := {y | H y ≤ 1}
    Measurable U → (∀ θ, |U θ| ≤ B) →
    (∀ θ : sphere (0:E) 1,
      |((H (θ:E))^(d+1))⁻¹ -
        (1-D*U θ+(D*(D+1)/2)*(U θ)^2)| ≤ ε) →
    |μ.real P / μ.real (closedBall (0:E) 1) -
      (1-D*(∫ θ, U θ ∂σ)+(D*(D+1)/2)*(∫ θ,(U θ)^2 ∂σ))| ≤ ε := by
  intro E μ σ D H U P hU hUb hErr
  let a : ℝ := D*(D+1)/2
  let U₂ := fun θ => (U θ)^2
  let Q := fun θ => 1-D*U θ+a*U₂ θ
  let W : sphere (0:E) 1 → ℝ := fun θ => ((H (θ:E))^(d+1))⁻¹
  obtain ⟨_,_,hσ,hvol,_⟩ :=
    manuscript_actual_original_polar_volume_and_weight_mass K hK hc hSym hInterior
  have : IsProbabilityMeasure σ := ⟨hσ⟩
  have hUi : Integrable U σ := Integrable.of_bound hU.aestronglyMeasurable B
    (Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hUb θ)
  have hU₂i : Integrable U₂ σ := Integrable.of_bound
    (hU.pow_const 2).aestronglyMeasurable (B^2) (Eventually.of_forall fun θ => by
      change ‖(U θ)^2‖ ≤ B^2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := pow_le_pow_left₀ (abs_nonneg (U θ)) (hUb θ) 2
      simpa only [sq_abs] using h)
  have h₁ : Integrable (fun θ => 1-D*U θ) σ :=
    (integrable_const (1:ℝ)).sub (hUi.const_mul D)
  have hQi : Integrable Q σ := h₁.add (hU₂i.const_mul a)
  have hQint : (∫ θ, Q θ ∂σ) =
      1-D*(∫ θ,U θ ∂σ)+a*(∫ θ,U₂ θ ∂σ) := by
    calc
      _ = (∫ θ, 1-D*U θ ∂σ) + ∫ θ, a*U₂ θ ∂σ :=
        integral_add h₁ (hU₂i.const_mul a)
      _ = _ := by
        rw [integral_sub (integrable_const (1:ℝ)) (hUi.const_mul D)]
        simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  have hH : Measurable (fun θ : sphere (0:E) 1 => H (θ:E)) := by
    have hEq : (fun θ : sphere (0:E) 1 => H (θ:E)) = fun θ => U θ+1 := by
      funext θ
      change H (θ:E) = H (θ:E)-1+1
      exact (sub_add_cancel _ _).symm
    rw [hEq]
    exact hU.add measurable_const
  have hWm : Measurable W := (hH.pow_const _).inv
  let z := fun θ => W θ-Q θ
  have hzMeas : AEStronglyMeasurable z σ :=
    hWm.aestronglyMeasurable.sub hQi.aestronglyMeasurable
  have hzBound : ∀ᵐ θ ∂σ, ‖z θ‖ ≤ ε :=
    Eventually.of_forall fun θ => by simpa only [Real.norm_eq_abs] using hErr θ
  have hzi : Integrable z σ := Integrable.of_bound hzMeas ε hzBound
  have hW : Integrable W σ := by
    have hEq : z+Q = W := by
      funext θ
      change (W θ-Q θ)+Q θ = W θ
      exact sub_add_cancel _ _
    rw [←hEq]
    exact hzi.add hQi
  change |μ.real P / μ.real (closedBall (0:E) 1) -
    (1-D*(∫ θ,U θ ∂σ)+a*(∫ θ,U₂ θ ∂σ))| ≤ ε
  have hvolW : μ.real P / μ.real (closedBall (0:E) 1) = ∫ θ, W θ ∂σ := hvol
  rw [hvolW,←hQint,←integral_sub hW hQi]
  have hnorm := norm_integral_le_integral_norm z (μ := σ)
  have hle := integral_mono_ae hzi.norm (integrable_const ε) hzBound
  rw [integral_const,probReal_univ,one_smul] at hle
  simpa only [Real.norm_eq_abs] using hnorm.trans hle

end TuranConvex
