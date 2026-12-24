module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalPolarVolumeAndWeightMass
import TuranConvex.ManuscriptActualOriginalOmegaRowPolar
import TuranConvex.ManuscriptActualOriginalOmegaRowLowerAE
import TuranConvex.ManuscriptWeightedRowLowerControlsNormalizedMass
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_normalized_spectrum_Omega_pairing
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f) (hfI : Integrable f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let polarK : Set E := {y | H y ≤ 1}
    let e₀ : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e₀.val)
    let Ω := fun ξ : E => ‖Φ (H ξ)‖
    let F := compareShapeVariation_manuscriptLiteralFourier f
    F 0 = 1 → Integrable F μ → (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) →
      Function.Even F → μ.real polarK/b^2 ≤ κ * ∫ ξ : E, Real.sqrt (F ξ).re * Ω ξ ∂μ := by
  intro E μ B b κ H polarK e₀ Φ Ω F hF0 hFI hFR hFNon hFE
  let S := sphere (0 : E) 1
  let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
  let h := fun θ : S => H θ.val
  let ω := σ.withDensity (fun θ : S => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
  let P := fun ξ : E => Real.sqrt (F ξ).re * Ω ξ
  let L := fun θ : S => ∫ x : E, P ((‖x‖/h θ) • θ.val) ∂μ
  let J := ∫ x : E, P x ∂μ
  have hRows : Integrable L ω ∧ (∫ θ : S, L θ ∂ω) = J :=
    manuscript_actual_original_Omega_row_polar K hK hConv hSym hInt f hfI hFI hFNon
  have hLower : ∀ᵐ θ : S ∂ω, 1 ≤ (b*κ)* L θ :=
    manuscript_actual_original_Omega_row_lower_ae K hK hConv hSym hInt f hf hComp hfI hSupp
      hF0 hFI hFR hFNon hFE
  have hω : ω.real univ = μ.real polarK / b :=
    (manuscript_actual_original_polar_volume_and_weight_mass K hK hConv hSym hInt).2.2.2.2
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  exact manuscript_weighted_row_lower_controls_normalized_mass ω L b κ (μ.real polarK) J
    hb hRows.1 hRows.2 hω hLower

end TuranConvex
