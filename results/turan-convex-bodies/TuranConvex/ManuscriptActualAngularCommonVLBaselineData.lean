module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualAmbientCommonVComparisonData
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.ManuscriptActualComparisonSupportBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

private theorem manuscript_actual_weighted_polar_radial_profile_integral_real
    {d : ℕ} (f : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hf : Integrable f)
    (h : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 → ℝ)
    (hC : Continuous h) (hh : ∀ θ, 0 < h θ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let ω := σ.withDensity (fun θ => ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)))
    let A := fun θ : sphere (0 : E) 1 => ∫ x : E, f ((‖x‖ / h θ) • (θ : E)) ∂μ
    Integrable A ω ∧ (∫ θ, A θ ∂ω) = ∫ x, f x ∂μ := by
  intro E μ ν σ ω A
  obtain ⟨hi,heq⟩ := manuscript_actual_weighted_polar_radial_profile_integral
    (fun x => (f x : ℂ)) hf.ofReal h hC hh
  change Integrable (fun θ : sphere (0 : E) 1 =>
    ∫ x : E, (f ((‖x‖ / h θ) • (θ : E)) : ℂ) ∂μ) ω at hi
  change (∫ θ : sphere (0 : E) 1,
    (∫ x : E, (f ((‖x‖ / h θ) • (θ : E)) : ℂ) ∂μ) ∂ω) = ∫ x, (f x : ℂ) ∂μ at heq
  have hFun : (fun θ : sphere (0 : E) 1 =>
    ∫ x : E, (f ((‖x‖ / h θ) • (θ : E)) : ℂ) ∂μ) = fun θ => (A θ : ℂ) := by
    funext θ
    exact integral_complex_ofReal
  rw [hFun] at hi heq
  rw [integral_complex_ofReal,integral_complex_ofReal] at heq
  exact ⟨Integrable.iff_ofReal.mpr hi,Complex.ofReal_injective heq⟩

/-- Original angular baseline: the same V and same body support scale in both
literal radial factors. Exact normalized spectral energy and exact cancellation
both hold for the actual h⁻ᴰ surface weight, with integrability. -/
public theorem manuscript_actual_angular_common_V_L_baseline_data
    {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin (d+1)))) (hL : IsCompact L)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ L)
    (hTop : L ⊆ closedBall 0 2)
    (V : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hVC : Continuous V)
    (hVS : tsupport V ⊆ closedBall 0 (1/2)) (hVI : Integrable V)
    (hV₂ : MemLp (fun x => (V x : ℂ)) 2 volume) (hV0 : (∫ x, V x) = 0) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' L)
    let ω := σ.withDensity (fun θ => ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (L.indicator (fun _ : E => (↑((μ.real L)⁻¹) : ℂ)))
    let F := compareShapeVariation_manuscriptLiteralFourier (fun x => (V x : ℂ))
    let ψ := fun (θ : sphere (0 : E) 1) (t : ℝ) => Θ ((t / h θ) • (θ : E))
    let v := fun (θ : sphere (0 : E) 1) (t : ℝ) => F ((t / h θ) • (θ : E))
    let κ := (b * ((2*Real.pi)^(d+1))⁻¹)
    let G := fun θ => κ * ∫ ξ : E, (v θ ‖ξ‖ * conj (ψ θ ‖ξ‖)).re ∂μ
    let B := fun θ => κ * ∫ ξ : E, ‖v θ ‖ξ‖‖^2 ∂μ
    Integrable G ω ∧ (∫ θ, G θ ∂ω) = 0 ∧
      Integrable B ω ∧ (∫ θ, B θ ∂ω) = b * ∫ x, (V x)^2 ∂μ := by
  intro E μ b ν σ h ω Θ F ψ v κ G B
  have hH := manuscript_actual_comparison_support_bounds L hL hHalf hTop
  have hPos (θ : sphere (0 : E) 1) : 0 < h θ :=
    lt_of_lt_of_le (half_pos zero_lt_one) ((hH.2 θ).1)
  obtain ⟨hRI,hR0,hEI,hE⟩ :=
    manuscript_actual_ambient_common_V_comparison_data L hL hHalf V hVC hVS hVI hV₂ hV0
  let R := fun ξ => (F ξ * conj (Θ ξ)).re
  let M := fun ξ => ‖F ξ‖^2
  obtain ⟨hGI,hG0⟩ := manuscript_actual_weighted_polar_radial_profile_integral_real R hRI h hH.1 hPos
  obtain ⟨hBI,hB0⟩ := manuscript_actual_weighted_polar_radial_profile_integral_real M hEI h hH.1 hPos
  change (∫ θ, (∫ ξ : E, (v θ ‖ξ‖ * conj (ψ θ ‖ξ‖)).re ∂μ) ∂ω) =
    (∫ ξ, R ξ ∂μ) at hG0
  change (∫ θ, ∫ ξ : E, ‖v θ ‖ξ‖‖^2 ∂μ ∂ω) = (∫ ξ, M ξ ∂μ) at hB0
  refine ⟨hGI.const_mul κ,?_,hBI.const_mul κ,?_⟩
  · change (∫ θ, κ * ∫ ξ : E, (v θ ‖ξ‖ * conj (ψ θ ‖ξ‖)).re ∂μ ∂ω) = 0
    rw [integral_const_mul,hG0,hR0,mul_zero]
  · change (∫ θ, κ * ∫ ξ : E, ‖v θ ‖ξ‖‖^2 ∂μ ∂ω) = b * ∫ x, (V x)^2 ∂μ
    rw [integral_const_mul,hB0]
    exact hE

end TuranConvex
