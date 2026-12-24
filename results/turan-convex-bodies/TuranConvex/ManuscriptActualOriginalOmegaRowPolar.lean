module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalSupportPositiveHomogeneous
import TuranConvex.ManuscriptActualOriginalGlobalOmegaL2AndMass
import TuranConvex.ManuscriptActualWeightedPolarRadialProfileIntegral
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptLpTwoFromNormSquare
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_Omega_row_polar
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hfI : Integrable f) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let e₀ : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e₀.val)
    let Ω := fun ξ : E => ‖Φ (H ξ)‖
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let S := sphere (0 : E) 1
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let h := fun θ : S => H θ.val
    let ω := σ.withDensity (fun θ : S => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    let P := fun ξ : E => Real.sqrt (F ξ).re * Ω ξ
    let L := fun θ : S => ∫ x : E, P ((‖x‖/h θ) • θ.val) ∂μ
    Integrable F μ → (∀ ξ, 0 ≤ (F ξ).re) →
      Integrable L ω ∧ (∫ θ : S, L θ ∂ω) = ∫ ξ : E, P ξ ∂μ := by
  intro E μ B b H e₀ Φ Ω F S σ h ω P L hFI hFNon
  let A := fun ξ : E => Real.sqrt (F ξ).re
  have hKS := manuscript_actual_original_support_positive_homogeneous K hK hConv hSym hInt
  have hHC : Continuous H := hKS.1
  have hPos (θ : S) : 0 < h θ := hKS.2.1 θ
  have hΩ₂ : MemLp Ω 2 μ :=
    (manuscript_actual_original_global_Omega_L2_and_mass K hK hConv hSym hInt).2.1
  have hFC : Continuous F := (compareShapeVariation_literalFourier_continuous_bounded f hfI).1
  have hW : Integrable (fun ξ : E => (F ξ).re) μ := Complex.reCLM.integrable_comp hFI
  have hA₂ : MemLp A 2 μ := by
    refine manuscript_memLp_two_of_integrable_norm_sq A
      (Real.continuous_sqrt.comp (Complex.continuous_re.comp hFC)).aestronglyMeasurable ?_
    exact hW.congr (ae_of_all μ fun ξ => by
      change (F ξ).re = ‖Real.sqrt (F ξ).re‖^2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hFNon ξ)])
  have hPI : Integrable P μ := hA₂.integrable_mul hΩ₂
  have hPpolar := manuscript_actual_weighted_polar_radial_profile_integral
    (fun ξ : E => (P ξ : ℂ)) hPI.ofReal h (hHC.comp continuous_subtypeVal) hPos
  let Lc := fun θ : S => ∫ x : E, (P ((‖x‖/h θ) • θ.val) : ℂ) ∂μ
  have hLC (θ : S) : Lc θ = (L θ : ℂ) := integral_complex_ofReal
  have hLCI : Integrable Lc ω := hPpolar.1
  have hLI : Integrable L ω := by
    refine (Complex.reCLM.integrable_comp hLCI).congr ?_
    exact ae_of_all ω fun θ => by
      change (Lc θ).re = L θ
      rw [hLC θ,Complex.ofReal_re]
  have hVolEq : (∫ θ : S, L θ ∂ω) = ∫ ξ : E, P ξ ∂μ := by
    have hEq : (∫ θ : S, Lc θ ∂ω) = ∫ ξ : E, (P ξ : ℂ) ∂μ := hPpolar.2
    simp_rw [hLC] at hEq
    rw [integral_complex_ofReal,integral_complex_ofReal] at hEq
    exact Complex.ofReal_injective hEq
  exact ⟨hLI,hVolEq⟩

end TuranConvex
