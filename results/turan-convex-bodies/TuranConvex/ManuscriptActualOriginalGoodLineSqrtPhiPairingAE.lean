module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualDividedRayEnergyAE
import TuranConvex.ManuscriptActualOriginalGoodLineSqrtPhiPairing
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_good_line_sqrt_phi_pairing_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f) (hfI : Integrable f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let S := sphere (0 : E) 1
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let h := fun θ : S => sSup ((fun y => inner ℝ θ.val y) '' K)
    let ω := σ.withDensity (fun θ : S => (Real.toNNReal (((h θ)^(d+1))⁻¹) : ℝ≥0∞))
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e₀.val)
    (∀ θ, 0 < h θ) → F 0 = 1 → Integrable F μ →
      (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) → Function.Even F →
      MemLp (fun ξ : E => Φ ‖ξ‖) 2 μ →
      ∀ᵐ θ : S ∂ω, 1 ≤ (b*κ)*∫ ξ : E,
        Real.sqrt ((F ((‖ξ‖/h θ) • θ.val)).re) * ‖Φ ‖ξ‖‖ ∂μ := by
  intro E μ σ S B b κ h ω F Φ hPos hF0 hFI hFR hFNon hFE hΦ
  have hdim : Module.finrank ℝ E - 1 = d := by
    rw [finrank_euclideanSpace_fin,Nat.add_sub_cancel]
  have H := manuscript_actual_divided_ray_energy_ae μ F hFI hFE h hPos d hdim
  have habs : ω ≪ σ := MeasureTheory.withDensity_absolutelyContinuous σ _
  filter_upwards [H.filter_mono habs.ae_le] with θ hθ
  exact manuscript_actual_original_good_line_sqrt_phi_pairing K hK hSym θ e₀ (hPos θ)
    f hf hComp hfI hSupp hF0 (fun t => hFR _) (fun t => hFNon _) hθ.1 hθ.2 hΦ

end TuranConvex
