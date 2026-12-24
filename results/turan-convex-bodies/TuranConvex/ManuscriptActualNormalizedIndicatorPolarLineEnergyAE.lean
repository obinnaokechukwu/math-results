module
public import TuranConvex.ManuscriptActualNormalizedPolarLineEnergyAE
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TuranConvex.ManuscriptLiteralFourierMemLpActual

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_normalized_indicator_polar_line_L2_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let F := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      IntegrableOn (fun t : ℝ => t^d * ‖F (((h θ)⁻¹*t) • (θ : E))‖^2) (Ioi 0) := by
  intro E μ ν σ F h
  let g : E → ℂ := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
  have hKm : NullMeasurableSet K μ := hK.isClosed.measurableSet.nullMeasurableSet
  have hKtop : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hg₁ : Integrable g :=
    memLp_one_iff_integrable.1 (memLp_indicator_const 1 hKm _ (.inr hKtop))
  have hg₂ : MemLp g 2 μ := memLp_indicator_const 2 hKm _ (.inr hKtop)
  have hF : MemLp F 2 μ := manuscript_literal_Fourier_memLp_actual g hg₁ hg₂
  have H := manuscript_memLp2_actual_normalized_polar_line_energy_ae μ F hF h hh
  have hdim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun m : ℕ => m - 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
  have hσ : σ = (μ.toSphere univ)⁻¹ • μ.toSphere := rfl
  rw [hdim] at H
  rw [hσ]
  exact H

end TuranConvex
