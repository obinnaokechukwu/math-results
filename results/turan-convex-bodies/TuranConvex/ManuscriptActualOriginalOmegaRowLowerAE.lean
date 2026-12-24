module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalSupportPositiveHomogeneous
import TuranConvex.ManuscriptActualDistinguishedUnitBallRadialProfileEnergy
import TuranConvex.ManuscriptActualOriginalGoodLineSqrtPhiPairingAE

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_Omega_row_lower_ae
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
    F 0 = 1 → Integrable F μ → (∀ ξ, (F ξ).im = 0) → (∀ ξ, 0 ≤ (F ξ).re) →
      Function.Even F → ∀ᵐ θ : S ∂ω, 1 ≤ (b*κ)*L θ := by
  intro E μ B b κ H e₀ Φ Ω F S σ h ω P L hF0 hFI hFR hFNon hFE
  have hKS := manuscript_actual_original_support_positive_homogeneous K hK hConv hSym hInt
  have hPos (θ : S) : 0 < h θ := hKS.2.1 θ
  have hHom (s : ℝ) (x : E) (hs : 0 ≤ s) : H (s • x) = s * H x := hKS.2.2 s x hs
  have hΦ₂ : MemLp (fun x : E => Φ ‖x‖) 2 μ :=
    (manuscript_actual_distinguished_unit_ball_radial_profile_energy d).2.1
  let h' := fun θ : S => sSup ((fun y : E => inner ℝ θ.val y) '' K)
  have hh : h' = h := by
    funext θ
    apply congrArg sSup
    apply congrArg (fun a : E → ℝ => a '' K)
    funext y
    exact real_inner_comm _ _
  have hPos' (θ : S) : 0 < h' θ := by rw [hh]; exact hPos θ
  have hGood := manuscript_actual_original_good_line_sqrt_phi_pairing_ae
    K hK hSym e₀ f hf hComp hfI hSupp hPos' hF0 hFI hFR hFNon hFE hΦ₂
  change ∀ᵐ θ : S ∂(σ.withDensity
    (fun θ : S => (Real.toNNReal (((h' θ)^(d+1))⁻¹) : ℝ≥0∞))),
    1 ≤ (b*κ)*∫ ξ : E,
      Real.sqrt ((F ((‖ξ‖/h' θ) • θ.val)).re)*‖Φ ‖ξ‖‖ ∂μ at hGood
  rw [hh] at hGood
  have hRow (θ : S) (x : E) :
      P ((‖x‖/h θ) • θ.val) = Real.sqrt ((F ((‖x‖/h θ) • θ.val)).re)*‖Φ ‖x‖‖ := by
    change _ * ‖Φ (H ((‖x‖/h θ) • θ.val))‖ = _
    rw [hHom _ _ (div_nonneg (norm_nonneg _) (hPos θ).le)]
    change _ * ‖Φ ((‖x‖/h θ) * h θ)‖ = _
    rw [div_mul_cancel₀ _ (hPos θ).ne']
  filter_upwards [hGood] with θ hθ
  have hL : L θ = ∫ x : E, Real.sqrt ((F ((‖x‖/h θ) • θ.val)).re)*‖Φ ‖x‖‖ ∂μ :=
    integral_congr_ae (ae_of_all μ (hRow θ))
  rwa [hL]

end TuranConvex
