module
public import TuranConvex.ManuscriptActualOriginalGoodLineResidualWeightedDomainAEExport
public import TuranConvex.ManuscriptResidualSpectralPlateau
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptActualOriginalPhysicalResidualCompactDensityExport
import TuranConvex.ManuscriptActualOriginalPhysicalResidualReproductionExport
import TuranConvex.ManuscriptActualExplicitCutoffKernelUniformBound
import TuranConvex.ManuscriptWeightedReproductionTailFromProofOperands
import TuranConvex.ManuscriptRadiusFourWeightedResidualJetFromProofOperands
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_good_line_weighted_residual_jet_bound
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Continuous f)
    (hComp : HasCompactSupport f) (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let q := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let A := compareShapeVariation_manuscriptLiteralFourier f
    let Ψ := compareShapeVariation_manuscriptLiteralFourier q
    Integrable A → Function.Even A →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∀ g : ℝ → ℂ, Integrable g → Function.support g ⊆ Icc (-1) 1 →
        let c := manuscript_scalar_negative_fourier g
        let F := fun t => A ((t/h θ) • (θ : E))
        let ψ := fun t => Ψ ((t/h θ) • (θ : E))
        let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
        let R := fun t => F t - (a t)^2 + (a t - ψ t)^2
        (∀ t, F t = ((‖c t‖^2 : ℝ) : ℂ)) →
        let χ := fun s => (manuscript_residual_spectral_plateau s : ℂ)
        let C : ℂ := ↑((2*Real.pi)⁻¹)
        let B := 6 * ‖C‖
        let δ := 1 / (4 * (B+1))
        let W := ∫ t : ℝ, |t|^d * ‖R t‖
        ∀ n, ‖iteratedDeriv n R 0‖ ≤
          4^n * ((‖C‖ * (∫ s : ℝ, ‖χ s‖)) * ((2/δ^d)*W)) := by
  intro E μ ν σ q h A Ψ hA hAE
  have hDom := manuscript_actual_original_good_line_residual_weighted_domain_ae_export K hK hSym
    hb hh f (hf.integrable_of_hasCompactSupport hComp) hA hAE
  filter_upwards [hDom] with θ Hθ
  intro g hg hgS c F ψ a R hSq χ C B δ W
  have hd : Integrable R ∧ Integrable (fun t : ℝ => |t|^d * ‖R t‖) ∧
      ∀ t, ‖a t - ψ t‖^2 ≤ ‖R t‖ := Hθ g hg hSq
  let k := fun t => C * manuscript_scalar_negative_fourier χ t
  have hk : 0 ≤ B ∧ ∀ t : ℝ, ‖k t‖ ≤ B := manuscript_actual_explicit_cutoff_kernel_uniform_bound
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hRep : ∀ t : ℝ, (∫ y : ℝ, R (t-y) * k y) = R t :=
    manuscript_actual_original_physical_residual_reproduction_export K hK hSym hb
      (θ : E) hθ (hh θ) f hf hComp hSupp g hg hgS
  have hTail : (∫ t : ℝ, ‖R t‖) ≤ (2/δ^d)*W :=
    manuscript_weighted_reproduction_tail_from_proof_operands d R k B hk.1 hd.1 hd.2.1 hk.2 hRep
  let r := fun s => C*(χ s*(∫ x : ℝ, R x * Complex.exp ((x*s : ℝ)*Complex.I)))
  have hρ : Integrable r ∧ Function.support r ⊆ Icc (-4) 4 ∧
      (∫ s : ℝ, ‖r s‖) ≤ ‖C‖ * (∫ x : ℝ, ‖R x‖) * (∫ s : ℝ, ‖χ s‖) ∧
      ∀ t, R t = manuscript_scalar_negative_fourier r t :=
    manuscript_actual_original_physical_residual_compact_density_export K hK hSym hb
      (θ : E) hθ (hh θ) f hf hComp hSupp g hg hgS hd.1
  let M := ‖C‖ * (∫ s : ℝ, ‖χ s‖)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hρ' : (∫ s : ℝ, ‖r s‖) ≤ M * (∫ t : ℝ, ‖R t‖) :=
    hρ.2.2.1.trans_eq (mul_right_comm ‖C‖ (∫ t : ℝ, ‖R t‖) (∫ s : ℝ, ‖χ s‖))
  exact manuscript_radius_four_weighted_residual_jet_from_proof_operands R M W δ d
    hM ⟨r,hρ.1,hρ.2.1,hρ',hρ.2.2.2⟩ hTail

end TuranConvex
