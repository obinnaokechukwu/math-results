module
public import TuranConvex.Interface
public import TuranConvex.PolarCoordinates

import all TuranConvex.Interface
import TuranConvex.DirectionalLine
import TuranConvex.SpectralPositivity
import TuranConvex.PolarPenalty
import TuranConvex.AngularMomentDerivatives
import TuranConvex.CommonAngularHessian
import TuranConvex.GoodLinePenalty

public section
open MeasureTheory
open scoped ComplexOrder Pointwise FourierTransform

namespace TuranConvex
/-- The common actual physical moment matrix pays the penalized directional
line bound after integration against the true polar-ray weight. -/
theorem angular_polar_weighted_penalty_le_mass {d : ℕ} (hd : 0 < d)
    (K : SymmetricBody d) (f : Ambient d → ℝ) (hfc : Continuous f) (hfi : Integrable f)
    (hfs : tsupport f ⊆ (2 : ℝ) • (K.val : Set (Ambient d))) :
    let Fc := angularFourier (fun x : Ambient d ↦ (f x : ℂ))
    let F := fun ξ : Ambient d ↦ (Fc ξ).re
    let b := (volume : Measure (Ambient d)).real (Metric.closedBall (0 : Ambient d) 1)
    let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
      ((d : ℝ)+2)/2 * (∫ x : Ambient d, x i * x j * f x)
    let s := fun θ : polarUnitSphere d ↦
      (∑ i : Fin d, ∑ j : Fin d, (θ : Ambient d) i * A i j * (θ : Ambient d) j) /
        (h θ)^2 - 1
    let penalty := fun θ : polarUnitSphere d ↦ polarPenalty d (s θ)
    (∀ ξ, (0 : ℂ) ≤ Fc ξ) →
    Fc 0 = 1 → Function.Even Fc → Integrable F →
      A.transpose = A ∧
      Integrable penalty (polarRayWeight h) ∧
      (∫ θ : polarUnitSphere d, 1 + penalty θ ∂polarRayWeight h) ≤
        (b / (2 * Real.pi)^d) * (∫ ξ : Ambient d, F ξ) := by
  let G := fun x : Ambient d ↦ (f x : ℂ)
  let Fc := angularFourier G
  let F := fun ξ : Ambient d ↦ (Fc ξ).re
  let b := (volume : Measure (Ambient d)).real (Metric.closedBall (0 : Ambient d) 1)
  let τ := 2*Real.pi
  let h := fun θ : polarUnitSphere d ↦ convexBodySupport K (θ : Ambient d)
  let ω := polarRayWeight h
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j ↦
      ((d:ℝ)+2)/2 * (∫ x : Ambient d, x i*x j*f x)
  let Q := fun θ : polarUnitSphere d ↦
    ∑ i : Fin d, ∑ j : Fin d, (θ : Ambient d) i * A i j * (θ : Ambient d) j
  let s := fun θ : polarUnitSphere d ↦ Q θ/(h θ)^2-1
  let penalty := fun θ : polarUnitSphere d ↦ polarPenalty d (s θ)
  change (∀ ξ, (0:ℂ)≤Fc ξ) → Fc 0=1 → Function.Even Fc → Integrable F →
    A.transpose=A ∧ Integrable penalty ω ∧
    (∫ θ : polarUnitSphere d, 1+penalty θ ∂ω) ≤ (b/τ^d)*(∫ ξ : Ambient d, F ξ)
  intro hFn hF0 hFe hFi
  have hτ : τ≠0 := by unfold τ; positivity
  have hG : Continuous G := Complex.continuous_ofReal.comp hfc
  have hGi : Integrable G := hfi.ofReal
  have hGS : tsupport G=tsupport f := by
    have H : Function.support G=Function.support f := by
      ext x
      simp [G,Function.mem_support]
    exact congrArg closure H
  have hGsub : tsupport G⊆(2:ℝ) • (K.val : Set (Ambient d)) := hGS.symm ▸ hfs
  have hKc : IsCompact ((2:ℝ) • (K.val : Set (Ambient d))) := K.val.isCompact.smul _
  have hGc : HasCompactSupport G := hKc.of_isClosed_subset (isClosed_tsupport _) hGsub
  have hfc' : HasCompactSupport f := hKc.of_isClosed_subset (isClosed_tsupport _) hfs
  have hFour : Fc = fun ξ ↦ (𝓕 G) (τ⁻¹ • ξ) := by
    funext ξ
    have H := angularFourier_two_pi G (τ⁻¹ • ξ)
    change angularFourier G (τ • (τ⁻¹ • ξ)) = (𝓕 G) (τ⁻¹ • ξ) at H
    simpa only [smul_smul,mul_inv_cancel₀ hτ,one_smul] using H
  have hStd : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hGi
  have hFc : Continuous Fc := by
    rw [hFour]
    exact hStd.comp (continuous_const_smul τ⁻¹)
  have hF : Continuous F := Complex.continuous_re.comp hFc
  have hFpos (ξ : Ambient d) : 0≤F ξ := (Complex.nonneg_iff.mp (hFn ξ)).1
  obtain ⟨hhc, hhp⟩ := convexBodySupport_continuous_pos K
  have hh : Continuous h := hhc.comp continuous_subtypeVal
  have hp (θ : polarUnitSphere d) : 0<h θ := hhp θ
  obtain ⟨hgood,hcosti,hcosti_eq⟩ := integral_rescaledPolarLineCost hd h hh hp F hF hFi hFpos
  have hSym := real_angular_curvature_common_matrix f hfi hfc'
  change A.transpose=A ∧ ∀ (θ : Ambient d) (a : ℝ), a≠0 →
    (-(((d:ℝ)+2)/2)*(deriv (deriv (fun t : ℝ ↦ Fc ((t/a) • θ))) 0).re) =
    (∑ i : Fin d, ∑ j : Fin d, θ i*A i j*θ j)/a^2 at hSym
  have hpt : ∀ᵐ θ ∂ω, 1 + penalty θ ≤ rescaledPolarLineCost h F θ := by
    filter_upwards [hgood] with θ hθcost
    have hθnorm : ‖(θ : Ambient d)‖=1 := by simp
    let P := fun t : ℝ ↦ Fc ((t/h θ) • (θ : Ambient d))
    let R := fun t : ℝ ↦ (P t).re
    have hLine := actual_directional_entire_factor K (θ:Ambient d) hθnorm G hG hGsub hFn hF0 hFe
    have hH : sSup ((fun x : Ambient d ↦ inner ℝ (θ:Ambient d) x) '' (K.val : Set (Ambient d))) =
        h θ := by
      unfold h convexBodySupport
      congr 2
      funext x
      exact real_inner_comm _ _
    rw [hH] at hLine
    obtain ⟨_,g,c,hgs,hgm,hgc,hcd,hc0,hcF,_⟩ := hLine
    have hi : Integrable g :=
      (integrableOn_iff_integrable_of_support_subset ((subset_tsupport g).trans hgs)).mp
        ((hgm.restrict (Set.Icc (-1:ℝ) 1)).integrable (by norm_num))
    have hec : c = fun z : ℂ ↦ ∫ x : ℝ, g x*Complex.exp (-Complex.I*z*x) := funext hgc
    have hg0 : (∫ x : ℝ, g x)=1 := by
      have H := hc0
      rw [hec] at H
      simpa using H
    have hRe : Function.Even R := by
      intro t
      dsimp [R,P]
      rw [neg_div,neg_smul,hFe]
    have hct (t : ℝ) : R t=‖c (t:ℂ)‖^2 := by
      exact congrArg Complex.re (hcF t)
    have hRi : Integrable (fun ξ : Ambient d ↦ R ‖ξ‖) volume := hθcost
    have hcost := good_line_polar_penalty hd R hRe g hi hgs hg0
      (hec ▸ hcd) (by simpa only [hec] using hct) hRi
    let u : Ambient d := (h θ)⁻¹ • (θ : Ambient d)
    have hpLine : P = fun t : ℝ ↦ angularFourier G (t • u) := by
      funext t
      change angularFourier G ((t/h θ) • (θ:Ambient d)) = angularFourier G (t • u)
      simp [u,smul_smul,div_eq_mul_inv]
    have hdLine := angularFourier_directional_derivatives G hGi hGc u
    have hPd : Differentiable ℝ P := by
      rw [hpLine]
      exact fun t ↦ (hdLine.1 t).differentiableAt
    have hPdd : Differentiable ℝ (deriv P) := by
      rw [hpLine]
      exact fun t ↦ (hdLine.2 t).differentiableAt
    have deriv_re {q : ℝ → ℂ} (hq : Differentiable ℝ q) :
        deriv (fun t ↦ (q t).re) = fun t ↦ (deriv q t).re := by
      funext t
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hq t).hasDerivAt).deriv
    have hR' : deriv R = fun t ↦ (deriv P t).re := deriv_re hPd
    have hR'' : deriv (deriv R) 0=(deriv (deriv P) 0).re := by
      rw [hR']
      exact congrFun (deriv_re hPdd) 0
    have hSθ : -(((d:ℝ)+2)/2)*deriv (deriv R) 0-1 = s θ := by
      rw [hR'']
      unfold s Q
      exact congrArg (fun a : ℝ ↦ a-1) (hSym.2 θ (h θ) (hp θ).ne')
    change polarPenalty d (-(((d:ℝ)+2)/2)*deriv (deriv R) 0-1) ≤ rescaledPolarLineCost h F θ-1 at hcost
    rw [hSθ] at hcost
    change 1+polarPenalty d (s θ) ≤ rescaledPolarLineCost h F θ
    linarith only [hcost]
  have hsM : Measurable s := by
    have hv (i : Fin d) : Continuous (fun θ : polarUnitSphere d ↦ (θ : Ambient d) i) :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal
    have hQ : Continuous Q :=
      continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun j _ ↦
        ((hv i).mul continuous_const).mul (hv j)))
    exact (((hQ.div (hh.pow 2) (fun θ ↦ pow_ne_zero _ (hp θ).ne')).sub continuous_const)).measurable
  have hΦ (r : ℝ) : 0≤polarPenalty d r := by
    let C := polarPenaltyCoefficient d
    let y := max 0 (-r-(d:ℝ)/(2*C))
    rw [polarPenalty,(polarPenalty_isLeast d hd r).csInf_eq]
    change 0≤C*(r+y)^2+(d:ℝ)*y
    unfold C polarPenaltyCoefficient
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
  have hpenM : Measurable penalty := by
    unfold penalty
    simp_rw [polarPenalty_eq_piecewise d hd]
    exact Measurable.ite (measurableSet_le measurable_const hsM)
      ((hsM.pow_const 2).const_mul _) ((hsM.const_mul _).sub measurable_const)
  have hpeni : Integrable penalty ω := by
    refine hcosti.mono' hpenM.aestronglyMeasurable ?_
    filter_upwards [hpt] with θ hθ
    have hn : 0 ≤ penalty θ := hΦ (s θ)
    rw [Real.norm_of_nonneg hn]
    linarith only [hθ]
  refine ⟨hSym.1,hpeni,?_⟩
  have hOne := (integral_polarRayWeight_one_eq_polarVolume_div hd K).2.1
  have hI := integral_mono_ae (hOne.add hpeni) hcosti hpt
  exact hI.trans_eq hcosti_eq
end TuranConvex
