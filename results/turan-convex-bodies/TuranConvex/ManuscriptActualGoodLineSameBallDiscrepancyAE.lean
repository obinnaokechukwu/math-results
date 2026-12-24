module
public import TuranConvex.ManuscriptActualOriginalEvenFactorExport
public import TuranConvex.ManuscriptActualIndicatorProfileRealBallNormalizedAEExport
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.ManuscriptActualDividedRayEnergyAE
import TuranConvex.ManuscriptSameUnitBallNormalizedZeroMassDifference
import TuranConvex.ManuscriptActualEvenLineCarrierUnitMassOrigin

open MeasureTheory Set Metric
open scoped ENNReal Pointwise

namespace TuranConvex

public theorem manuscript_actual_good_line_same_ball_discrepancy_representative_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (hf : Continuous f) (hComp : HasCompactSupport f)
    (hSupp : Function.support f ⊆ (2 : ℝ) • K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := closedBall (0 : E) 1
    let b := μ.real S
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ)))
    let h := fun θ : sphere (0 : E) 1 => sSup ((fun y => inner ℝ (θ : E) y) '' K)
    let F := compareShapeVariation_manuscriptLiteralFourier f
    Integrable F μ → F 0 = 1 → (∀ x, (F x).im = 0) → (∀ x, 0 ≤ (F x).re) → Function.Even F →
    ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∃ g : ℝ → ℂ, Function.support g ⊆ Icc (-1) 1 ∧ Integrable g ∧ MemLp g 2 volume ∧
        (∫ s : ℝ, g s) = 1 ∧
        (∀ t : ℝ, F ((t/h θ) • (θ : E)) =
          ((‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 : ℝ) : ℂ)) ∧
        let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
        ∃ D : E → ℂ, tsupport D ⊆ S ∧ Integrable D ∧ MemLp D 2 μ ∧
          (∀ x, (D x).im = 0) ∧
          (∀ L : E ≃ₗᵢ[ℝ] E, (D ∘ L) =ᵐ[μ] D) ∧ (∫ x, D x ∂μ) = 0 ∧
          ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
            (b : ℂ) * (((T ξ).re : ℂ) - Θ ((‖ξ‖/h θ) • (θ : E))) := by
  intro E μ ν σ S b Θ h F hF₁ hF₀ hFreal hFnonneg hFe
  have hdim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun m : ℕ => m - 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
  have hRay := manuscript_actual_divided_ray_energy_ae μ F hF₁ hFe h hh d hdim
  have hPsi := manuscript_actual_indicator_profile_real_ball_normalized_ae_export K hK hSym hb hh
  have hΘ0 : Θ (0 : E) = 1 :=
    (manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb).2.2.1
  filter_upwards [hRay,hPsi] with θ hw hs
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  obtain ⟨g,hgS,hg₁,hg₂,hg0,hgF,U,hUS,hU₁,hU₂,hUR,hUL,hUF⟩ :=
    manuscript_actual_original_even_factor_export K hK hSym (θ : E) hθ (hh θ)
      f hf hComp hSupp hF₀ (fun t => hFreal _) (fun t => hFnonneg _) hw.1 hw.2
  obtain ⟨V,hVS,hV₁,hV₂,hVR,hVL,_hV0,hVF⟩ := hs
  let T := manuscript_pws_carrier_real_trace (manuscript_boas_kac_even_radial_carrier (d+1) g)
  let a := fun ξ : E => ((T ξ).re : ℂ)
  let ψ := fun ξ : E => Θ ((‖ξ‖/h θ) • (θ : E))
  have ha0 : a (0 : E) = 1 := by
    change ((T (0 : E)).re : ℂ) = 1
    have hT0 : T (0 : E) = 1 :=
      manuscript_actual_even_line_carrier_unit_mass_at_origin (d+1) g hgS hg₁ hg0
    rw [hT0,Complex.one_re,Complex.ofReal_one]
  have hψ0 : ψ (0 : E) = 1 := by
    change Θ ((‖(0 : E)‖/h θ) • (θ : E)) = 1
    rw [norm_zero,zero_div,zero_smul]
    exact hΘ0
  have H := manuscript_same_unit_ball_normalized_zero_mass_difference U V a ψ b
    hUS hVS hU₁ hV₁ hU₂ hV₂ hUR hVR hUL hVL hUF hVF (ha0.trans hψ0.symm)
  exact ⟨g,hgS,hg₁,hg₂,hg0,hgF,fun x => U x - V x,H⟩

end TuranConvex
