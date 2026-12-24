module
public import TuranConvex.ManuscriptSameFactorResidualWeightedDomain
public import TuranConvex.ManuscriptActualDividedRayEnergyAE
public import TuranConvex.ManuscriptActualNormalizedIndicatorPolarLineEnergyAE
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_original_good_line_residual_weighted_domain_ae
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (hh : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
      0 < sSup ((fun y => inner ℝ (θ : EuclideanSpace ℝ (Fin (d+1))) y) '' K))
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (hf : Integrable f) :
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
      ∀ g : ℝ → ℂ, Integrable g →
        let c := manuscript_scalar_negative_fourier g
        let F := fun t => A ((t/h θ) • (θ : E))
        let ψ := fun t => Ψ ((t/h θ) • (θ : E))
        let a := fun t => (((c t+c (-t))/2 : ℂ).re : ℂ)
        let R := fun t => F t - (a t)^2 + (a t - ψ t)^2
        (∀ t, F t = ((‖c t‖^2 : ℝ) : ℂ)) →
        Integrable R ∧ Integrable (fun t : ℝ => |t|^d * ‖R t‖) ∧
          ∀ t, ‖a t - ψ t‖^2 ≤ ‖R t‖ := by
  intro E μ ν σ q h A Ψ hA hAE
  have hdim : Module.finrank ℝ E - 1 = d :=
    (congrArg (fun m : ℕ => m - 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
  have hA' := manuscript_actual_divided_ray_energy_ae μ A hA hAE h hh d hdim
  have hΨ' := manuscript_actual_normalized_indicator_polar_line_L2_ae K hK hh
  have hq := manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hb
  have hAC : Continuous A := (compareShapeVariation_literalFourier_continuous_bounded f hf).1
  have hΨC : Continuous Ψ := (compareShapeVariation_literalFourier_continuous_bounded q hq.1).1
  filter_upwards [hA',hΨ'] with θ hAr hΨr
  intro g hg c F ψ a R hSq
  let W := fun t => (F t).re
  let V := fun t => (ψ t).re
  let b := fun t => (a t).re
  let Rr := fun t => W t-(b t)^2+(b t-V t)^2
  have he : Continuous (fun t : ℝ => (t/h θ) • (θ : E)) := by fun_prop
  have hWC : Continuous W := Complex.continuous_re.comp (hAC.comp he)
  have hVC : Continuous V := Complex.continuous_re.comp (hΨC.comp he)
  have hCc : Continuous c := by
    have H := (manuscript_actual_real_line_positive_phase_continuous g hg).comp continuous_neg
    have heq : (fun t : ℝ => ∫ x : ℝ, g x * Complex.exp ((x * -t : ℝ) * Complex.I)) = c := by
      funext t
      change _ = ∫ x : ℝ, g x * Complex.exp ((-(x*t) : ℝ) * Complex.I)
      simp only [mul_neg]
    have H' : Continuous (fun t : ℝ => ∫ x : ℝ, g x * Complex.exp ((x * -t : ℝ) * Complex.I)) := H
    rw [heq] at H'
    exact H'
  have hVr (t : ℝ) : (V t : ℂ) = ψ t :=
    Complex.conj_eq_iff_re.mp (hq.2.2.2.2 ((t/h θ) • (θ : E)))
  have hVe : Function.Even V := by
    intro t
    change (Ψ (((-t)/h θ) • (θ : E))).re = (Ψ ((t/h θ) • (θ : E))).re
    rw [neg_div,neg_smul]
    have hΨEven : Function.Even Ψ := hq.2.2.2.1
    exact congrArg Complex.re (hΨEven ((t/h θ) • (θ : E)))
  have hVw : IntegrableOn (fun t : ℝ => t^d * (V t)^2) (Ioi 0) := by
    refine IntegrableOn.congr_fun hΨr ?_ measurableSet_Ioi
    intro t _
    change t^d * ‖Ψ (((h θ)⁻¹*t) • (θ : E))‖^2 = _
    rw [mul_comm (h θ)⁻¹, ← div_eq_mul_inv]
    change t^d * ‖ψ t‖^2 = t^d * (V t)^2
    rw [← hVr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hSqR (t : ℝ) : ‖c t‖^2 = W t := by
    have H := congrArg Complex.re (hSq t)
    rw [Complex.ofReal_re] at H
    exact H.symm
  have hB (t : ℝ) : b t = ((c t+c (-t))/2).re := Complex.ofReal_re _
  have hD : Integrable Rr ∧ Integrable (fun t : ℝ => |t|^d * Rr t) ∧
      ∀ t, (b t - V t)^2 ≤ Rr t ∧ Rr t ≤ 2 * W t + 2 * (V t)^2 := by
    have hbFun : b = (fun t => ((c t+c (-t))/2).re) := funext hB
    simp only [Rr,hbFun]
    exact manuscript_same_factor_residual_weighted_domain d W V c hWC hVC hCc
      hAr.1 hVe hSqR hAr.2 hVw
  have hRc (t : ℝ) : R t = (Rr t : ℂ) := by
    have hFReal : F t = (W t : ℂ) := (hSq t).trans (congrArg Complex.ofReal (hSqR t))
    have hAReal : a t = (b t : ℂ) := (congrArg Complex.ofReal (hB t)).symm
    change F t-(a t)^2+(a t-ψ t)^2 = (↑(W t-(b t)^2+(b t-V t)^2) : ℂ)
    rw [hFReal,hAReal,← hVr]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow]
  have hNorm (t : ℝ) : ‖R t‖ = Rr t := by
    rw [hRc,Complex.norm_real,Real.norm_of_nonneg ((sq_nonneg _).trans (hD.2.2 t).1)]
  refine ⟨hD.1.ofReal.congr (ae_of_all _ fun t => (hRc t).symm),?_,?_⟩
  · exact hD.2.1.congr (ae_of_all _ fun t => by
      change |t|^d * Rr t = |t|^d * ‖R t‖
      rw [hNorm])
  · intro t
    have hAReal : a t = (b t : ℂ) := (congrArg Complex.ofReal (hB t)).symm
    rw [hAReal, ← hVr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, hNorm]
    exact (hD.2.2 t).1

end TuranConvex
