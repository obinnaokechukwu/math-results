module
public import TuranConvex.Interface

import all TuranConvex.Interface
import TuranConvex.PolarPenalty
import all TuranConvex.NormalizedLineCosts
import all TuranConvex.AngularMomentDerivatives
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

public section
open MeasureTheory
namespace TuranConvex
private theorem line_split {F : ℝ → ℝ} (hF : Function.Even F) (c : ℂ → ℂ)
    (hc : ∀ t : ℝ, F t = ‖c (t : ℂ)‖^2) (t : ℝ) :
    F t = ‖(c (t:ℂ)+c (-t:ℂ))/2‖^2 + ‖(c (t:ℂ)-c (-t:ℂ))/2‖^2 := by
  have h : ‖c (-t:ℂ)‖^2 = ‖c (t:ℂ)‖^2 := by
    simpa only [Complex.ofReal_neg] using (hc (-t)).symm.trans ((hF t).trans (hc t))
  rw [norm_div,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hp := @parallelogram_law_with_norm_mul ℂ ℂ _ _ _ (c (t:ℂ)) (c (-t:ℂ))
  rw [hc]
  nlinarith [hp, h]

private theorem line_real_restriction_derivatives (c : ℂ → ℂ) (hc : Differentiable ℂ c) :
    Differentiable ℝ (fun t : ℝ ↦ c (t:ℂ)) ∧
    Differentiable ℝ (deriv (fun t : ℝ ↦ c (t:ℂ))) := by
  have H (t : ℝ) : HasDerivAt (fun r : ℝ ↦ c (r:ℂ)) (deriv c (t:ℂ)) t :=
    (hc (t:ℂ)).hasDerivAt.comp_ofReal
  have He : deriv (fun t : ℝ ↦ c (t:ℂ)) = fun t : ℝ ↦ deriv c (t:ℂ) :=
    funext fun t ↦ (H t).deriv
  rw [He]
  exact ⟨fun t ↦ (H t).differentiableAt, fun t ↦
    (hc.deriv (t:ℂ)).hasDerivAt.comp_ofReal.differentiableAt⟩

private theorem deriv_clm_line (L : ℂ →L[ℝ] ℝ) {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) :
    deriv (fun t ↦ L (f t)) = fun t ↦ L (deriv f t) := by
  funext t
  exact (L.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv

private theorem hasDerivAt_real_sq {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun r ↦ f r ^ 2) (2*f t*deriv f t) t := by
  convert hf.hasDerivAt.fun_pow' 2 using 1
  simp [Finset.sum_range_succ]
  ring

private theorem real_deriv2_sq (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (t : ℝ) :
    deriv (deriv (fun r ↦ f r ^ 2)) t = 2*(deriv f t)^2 + 2*f t*deriv (deriv f) t := by
  have H : deriv (fun r ↦ f r ^ 2) = fun r ↦ (2*f r)*deriv f r :=
    funext fun r ↦ (hasDerivAt_real_sq (hf r)).deriv
  rw [H]
  have H' := (((hasDerivAt_const t (2:ℝ)).mul (hf t).hasDerivAt).mul (hdf t).hasDerivAt).deriv
  change deriv (fun r ↦ 2*f r*deriv f r) t = _ at H'
  rw [H']
  change (0*f t + 2*deriv f t)*deriv f t+(2*f t)*deriv (deriv f) t = _
  ring

private theorem norm_sq_parts (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

private theorem deriv_complex_line_sq (f : ℝ → ℂ) (hf : Differentiable ℝ f) :
    deriv (fun r ↦ ‖f r‖ ^ 2) =
      fun t ↦ 2*(f t).re*(deriv f t).re+2*(f t).im*(deriv f t).im := by
  let r : ℝ → ℝ := fun t ↦ (f t).re
  let j : ℝ → ℝ := fun t ↦ (f t).im
  have hr : Differentiable ℝ r := Complex.reCLM.differentiable.comp hf
  have hj : Differentiable ℝ j := Complex.imCLM.differentiable.comp hf
  have hrd : deriv r = fun t ↦ (deriv f t).re := deriv_clm_line Complex.reCLM hf
  have hjd : deriv j = fun t ↦ (deriv f t).im := deriv_clm_line Complex.imCLM hf
  have H : (fun x ↦ ‖f x‖^2) = fun t ↦ r t ^ 2 + j t ^ 2 := funext fun t ↦ norm_sq_parts (f t)
  rw [H]
  funext t
  have H' := ((hasDerivAt_real_sq (hr t)).add (hasDerivAt_real_sq (hj t))).deriv
  change deriv (fun x ↦ r x ^ 2 + j x ^ 2) t = _ at H'
  rw [H',hrd,hjd]

private theorem differentiable_deriv_complex_line_sq (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) :
    Differentiable ℝ (deriv (fun r ↦ ‖f r‖^2)) := by
  rw [deriv_complex_line_sq f hf]
  exact ((differentiable_const (c:= (2:ℝ))).mul
    (Complex.reCLM.differentiable.comp hf)).mul (Complex.reCLM.differentiable.comp hdf) |>.add
      (((differentiable_const (c:= (2:ℝ))).mul
        (Complex.imCLM.differentiable.comp hf)).mul (Complex.imCLM.differentiable.comp hdf))

private theorem complex_line_deriv2_sq (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (hdf : Differentiable ℝ (deriv f)) (t : ℝ) :
    deriv (deriv (fun r ↦ ‖f r‖ ^ 2)) t =
      2*‖deriv f t‖^2 + 2*(f t).re*(deriv (deriv f) t).re +
        2*(f t).im*(deriv (deriv f) t).im := by
  let r : ℝ → ℝ := fun u ↦ (f u).re
  let j : ℝ → ℝ := fun u ↦ (f u).im
  have hr : Differentiable ℝ r := Complex.reCLM.differentiable.comp hf
  have hj : Differentiable ℝ j := Complex.imCLM.differentiable.comp hf
  have hrd : deriv r = fun u ↦ (deriv f u).re := deriv_clm_line Complex.reCLM hf
  have hjd : deriv j = fun u ↦ (deriv f u).im := deriv_clm_line Complex.imCLM hf
  have hdr : Differentiable ℝ (deriv r) := hrd ▸ Complex.reCLM.differentiable.comp hdf
  have hdj : Differentiable ℝ (deriv j) := hjd ▸ Complex.imCLM.differentiable.comp hdf
  have hrdd : deriv (deriv r) = fun u ↦ (deriv (deriv f) u).re := by
    rw [hrd]; exact deriv_clm_line Complex.reCLM hdf
  have hjdd : deriv (deriv j) = fun u ↦ (deriv (deriv f) u).im := by
    rw [hjd]; exact deriv_clm_line Complex.imCLM hdf
  have H : (fun x ↦ ‖f x‖^2) = fun u ↦ r u ^ 2 + j u ^ 2 := funext fun u ↦ norm_sq_parts (f u)
  have hr1 : deriv (fun x ↦ r x ^ 2) = fun x ↦ 2 * r x * deriv r x :=
    funext fun x ↦ (hasDerivAt_real_sq (hr x)).deriv
  have hj1 : deriv (fun x ↦ j x ^ 2) = fun x ↦ 2 * j x * deriv j x :=
    funext fun x ↦ (hasDerivAt_real_sq (hj x)).deriv
  have H' : deriv (fun x ↦ r x ^ 2 + j x ^ 2) =
      deriv (fun x ↦ r x ^ 2) + deriv (fun x ↦ j x ^ 2) := by
    funext x
    have HH := ((hasDerivAt_real_sq (hr x)).add (hasDerivAt_real_sq (hj x))).deriv
    change deriv (fun x ↦ r x ^ 2 + j x ^ 2) x = _ at HH
    simpa only [Pi.add_apply,hr1,hj1] using HH
  rw [H,H',deriv_add ((hr1 ▸ ((differentiable_const (c:=(2:ℝ))).mul hr).mul hdr :
      Differentiable ℝ (deriv (fun x ↦ r x ^ 2))) t)
      ((hj1 ▸ ((differentiable_const (c:=(2:ℝ))).mul hj).mul hdj :
      Differentiable ℝ (deriv (fun x ↦ j x ^ 2))) t),
    real_deriv2_sq r hr hdr, real_deriv2_sq j hj hdj, hrdd,hjdd,hrd,hjd,norm_sq_parts]
  dsimp [r,j]
  ring

private theorem deriv_line_minus (f g : ℝ → ℂ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (deriv f)) (hdg : Differentiable ℝ (deriv g)) :
    deriv (deriv (fun t ↦ f t-g t)) = fun t ↦ deriv (deriv f) t-deriv (deriv g) t := by
  have H : deriv (fun t ↦ f t-g t) = fun t ↦ deriv f t-deriv g t := by
    funext t
    exact deriv_sub (hf t) (hg t)
  rw [H]
  funext t
  exact deriv_sub (hdf t) (hdg t)

private theorem deriv_complexify_realPart {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    deriv (fun t ↦ ((f t).re : ℂ)) = fun t ↦ (((deriv f t).re : ℝ):ℂ) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  funext t
  exact (L.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv


/-- The actual normalized, even real-axis line profile has a signed second
derivative determined by its even and odd compact Fourier factor. -/
theorem compact_line_second_deriv_of_even_sq {F : ℝ → ℝ} (hF : Function.Even F)
    (g : ℝ → ℂ) (hzero : (∫ t : ℝ, g t) = 1) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t * Complex.exp (-Complex.I * z * t)
    let ce := fun t : ℝ ↦ (c (t : ℂ) + c (-t : ℂ)) / 2
    let co := fun t : ℝ ↦ (c (t : ℂ) - c (-t : ℂ)) / 2
    Differentiable ℂ c →
    (∀ t : ℝ, F t = ‖c (t : ℂ)‖ ^ 2) →
    deriv (deriv F) 0 = 2 * (deriv (deriv ce) 0).re + 2 * ‖deriv co 0‖ ^ 2 := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t * Complex.exp (-Complex.I*z*t)
  let ceC := fun z : ℂ ↦ (c z+c (-z))/2
  let coC := fun z : ℂ ↦ (c z-c (-z))/2
  let ce := fun r : ℝ ↦ ceC (r:ℂ)
  let co := fun r : ℝ ↦ coC (r:ℂ)
  change Differentiable ℂ c → (∀ t : ℝ, F t = ‖c (t:ℂ)‖^2) →
    deriv (deriv F) 0 = 2*(deriv (deriv ce) 0).re+2*‖deriv co 0‖^2
  intro hc hfc
  have hced : Differentiable ℂ ceC := by dsimp [ceC];fun_prop
  have hcod : Differentiable ℂ coC := by dsimp [coC];fun_prop
  obtain ⟨he,hed⟩ := line_real_restriction_derivatives ceC hced
  obtain ⟨ho,hod⟩ := line_real_restriction_derivatives coC hcod
  change Differentiable ℝ ce at he
  change Differentiable ℝ (deriv ce) at hed
  change Differentiable ℝ co at ho
  change Differentiable ℝ (deriv co) at hod
  have heven : Function.Even ce := by
    intro t
    simp [ce,ceC,add_comm]
  have he0 : ce 0=1 := by simp [ce,ceC,c,hzero]
  have ho0 : co 0=0 := by simp [co,coC]
  have he0' : deriv ce 0=0 := by
    have H : (fun t : ℝ ↦ ce (-t)) = ce := funext heven
    have h := deriv_comp_neg ce (0:ℝ)
    rw [H,neg_zero] at h
    linear_combination (1/2:ℂ)*h
  have H : F = fun t ↦ ‖ce t‖^2+‖co t‖^2 := funext fun t ↦ line_split hF c hfc t
  let q (f : ℝ → ℂ) := fun t : ℝ ↦ ‖f t‖^2
  have qd {f : ℝ → ℂ} (hd : Differentiable ℝ f) : Differentiable ℝ (q f) := by
    have H : q f = fun t ↦ (f t).re^2+(f t).im^2 := funext fun t ↦ norm_sq_parts (f t)
    rw [H]
    exact ((Complex.reCLM.differentiable.comp hd).pow 2).add
      ((Complex.imCLM.differentiable.comp hd).pow 2)
  change F = fun t ↦ q ce t+q co t at H
  have Hd : deriv F = deriv (q ce) + deriv (q co) := by
    rw [H]
    funext t
    change deriv (q ce+q co) t = _
    exact deriv_add (qd he t) (qd ho t)
  rw [Hd,deriv_add (differentiable_deriv_complex_line_sq ce he hed 0)
    (differentiable_deriv_complex_line_sq co ho hod 0)]
  change deriv (deriv (fun r ↦ ‖ce r‖^2)) 0+deriv (deriv (fun r ↦ ‖co r‖^2)) 0 = _
  rw [complex_line_deriv2_sq ce he hed,complex_line_deriv2_sq co ho hod, he0,ho0,he0']
  simp

/-- Literal normalized cost of a good even Fourier line and the scalar
polar penalty at its actual scaled second derivative at the origin. -/
theorem good_line_polar_penalty {d : ℕ} (hd : 0 < d)
    (F : ℝ → ℝ) (hF : Function.Even F) (g : ℝ → ℂ) (hgi : Integrable g)
    (hg : tsupport g ⊆ Set.Icc (-1 : ℝ) 1) (hzero : (∫ t : ℝ, g t) = 1) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t * Complex.exp (-Complex.I * z * t)
    let b := (volume : Measure (Ambient d)).real (Metric.closedBall (0 : Ambient d) 1)
    Differentiable ℂ c →
    (∀ t : ℝ, F t = ‖c (t : ℂ)‖ ^ 2) →
    Integrable (fun ξ : Ambient d ↦ F ‖ξ‖) volume →
    polarPenalty d (-(((d : ℝ) + 2) / 2) * deriv (deriv F) 0 - 1) ≤
      (b / (2 * Real.pi) ^ d) * (∫ ξ : Ambient d, F ‖ξ‖) - 1 := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t * Complex.exp (-Complex.I*z*t)
  let ceC := fun z : ℂ ↦ (c z+c (-z))/2
  let coC := fun z : ℂ ↦ (c z-c (-z))/2
  let ce := fun t : ℝ ↦ ceC (t:ℂ)
  let co := fun t : ℝ ↦ coC (t:ℂ)
  let S := Metric.closedBall (0 : Ambient d) 1
  let b := (volume : Measure (Ambient d)).real S
  let μ := b / (2*Real.pi)^d
  let E := fun ξ : Ambient d ↦ ce ‖ξ‖
  let O := fun ξ : Ambient d ↦ co ‖ξ‖
  let A := fun ξ : Ambient d ↦ (E ξ).re
  let jf := S.indicator (fun _ : Ambient d ↦ (b:ℂ)⁻¹)
  let J := angularFourier jf
  let V := fun ξ : Ambient d ↦ ((A ξ:ℝ):ℂ)-J ξ
  let i : Fin d := ⟨0,hd⟩
  let e := EuclideanSpace.single i (1:ℝ)
  let φ := fun t : ℝ ↦ J (t • e)
  let a := fun t : ℝ ↦ (((ce t).re:ℝ):ℂ)
  let v := fun t : ℝ ↦ a t-φ t
  let s := -(((d:ℝ)+2)/2)*deriv (deriv F) 0-1
  let y := ((d:ℝ)+2)*‖deriv co 0‖^2
  change Differentiable ℂ c → (∀ t : ℝ, F t = ‖c (t:ℂ)‖^2) →
    Integrable (fun ξ : Ambient d ↦ F ‖ξ‖) volume →
    polarPenalty d s ≤ μ*(∫ ξ : Ambient d, F ‖ξ‖)-1
  intro hc hFc hfi
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hμ : 0≤μ := by exact div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hspl (ξ : Ambient d) : F ‖ξ‖=‖E ξ‖^2+‖O ξ‖^2 := line_split hF c hFc ‖ξ‖
  have hced : Differentiable ℂ ceC := by dsimp [ceC];fun_prop
  have hcod : Differentiable ℂ coC := by dsimp [coC];fun_prop
  obtain ⟨he,hed⟩ := line_real_restriction_derivatives ceC hced
  obtain ⟨ho,_⟩ := line_real_restriction_derivatives coC hcod
  change Differentiable ℝ ce at he
  change Differentiable ℝ (deriv ce) at hed
  change Differentiable ℝ co at ho
  have hie : Integrable (fun ξ : Ambient d ↦ ‖E ξ‖^2) volume :=
    hfi.mono' ((he.continuous.comp continuous_norm).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _),hspl]; linarith [sq_nonneg ‖O ξ‖])
  have hio : Integrable (fun ξ : Ambient d ↦ ‖O ξ‖^2) volume :=
    hfi.mono' ((ho.continuous.comp continuous_norm).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _),hspl]; linarith [sq_nonneg ‖E ξ‖])
  have hE : MemLp E 2 volume :=
    (memLp_two_iff_integrable_sq_norm (he.continuous.comp continuous_norm).aestronglyMeasurable).2 hie
  have hO : MemLp O 2 volume :=
    (memLp_two_iff_integrable_sq_norm (ho.continuous.comp continuous_norm).aestronglyMeasurable).2 hio
  have hA (ξ : Ambient d) : (A ξ)^2 ≤ ‖E ξ‖^2 := by
    dsimp only [A]
    rw [← sq_abs (E ξ).re]
    gcongr
    exact Complex.abs_re_le_norm (E ξ)
  have hai : Integrable (fun ξ : Ambient d ↦ (A ξ)^2) volume :=
    hie.mono' ((Complex.continuous_re.comp (he.continuous.comp continuous_norm)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hA ξ)
  have Hcost := normalized_compact_line_two_costs hd i g hgi hg hc hzero hE hO
  change ((d:ℝ)+2)^2 * ‖deriv (deriv v) 0‖^2 ≤
    (4/((d:ℝ)*((d:ℝ)+4))) * (μ*(∫ ξ : Ambient d, ‖V ξ‖^2)) ∧
      ‖deriv co 0‖^2 ≤ (μ*(∫ ξ : Ambient d, ‖O ξ‖^2))/((d:ℝ)*((d:ℝ)+2)) ∧
      deriv (deriv φ) 0 = -((1/((d:ℝ)+2):ℝ):ℂ) ∧
      μ*(∫ ξ : Ambient d, (A ξ)^2) = 1+μ*(∫ ξ : Ambient d, ‖V ξ‖^2) at Hcost
  obtain ⟨hcostE,hcostO,hφ0,hAE⟩ := Hcost
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSm := hS.measurableSet
  have hjf : Integrable jf := by
    unfold jf
    exact (integrableOn_const hS.measure_lt_top.ne).integrable_indicator hSm
  have hjfc : HasCompactSupport jf := by
    have H : Function.support jf ⊆ S := fun _ hx ↦ Set.support_indicator_subset hx
    exact hS.of_isClosed_subset (isClosed_tsupport _) (closure_minimal H hS.isClosed)
  have hφs := angularFourier_directional_derivatives jf hjf hjfc e
  have hφ : Differentiable ℝ φ := fun t ↦ (hφs.1 t).differentiableAt
  have hφd : Differentiable ℝ (deriv φ) := fun t ↦ (hφs.2 t).differentiableAt
  have ha : Differentiable ℝ a :=
    (Complex.ofRealCLM.comp Complex.reCLM).differentiable.comp he
  have had₀ : deriv a = fun t ↦ (((deriv ce t).re:ℝ):ℂ) := deriv_complexify_realPart he
  have had : Differentiable ℝ (deriv a) :=
    had₀ ▸ (Complex.ofRealCLM.comp Complex.reCLM).differentiable.comp hed
  have hadd : deriv (deriv a) = fun t ↦ (((deriv (deriv ce) t).re:ℝ):ℂ) := by
    rw [had₀]
    exact deriv_complexify_realPart hed
  have hvd : deriv (deriv v) 0 = deriv (deriv a) 0-deriv (deriv φ) 0 :=
    congrFun (deriv_line_minus a φ ha hφ had hφd) 0
  have hd2 : (0:ℝ)<(d:ℝ)+2 := by linarith
  have hd4 : (0:ℝ)<(d:ℝ)+4 := by linarith
  have hD : 0 < (d:ℝ)*((d:ℝ)+4) := mul_pos hd' hd4
  have hD' : 0 < (d:ℝ)*((d:ℝ)+2) := mul_pos hd' hd2
  have Hs : s+y = -((d:ℝ)+2)*(deriv (deriv v) 0).re := by
    have hdd := compact_line_second_deriv_of_even_sq hF g hzero hc hFc
    change deriv (deriv F) 0 = 2*(deriv (deriv ce) 0).re+2*‖deriv co 0‖^2 at hdd
    rw [hvd,hadd,hφ0]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.neg_re,s,y,hdd]
    field_simp
    ring
  have hsqs : (s+y)^2 ≤ ((d:ℝ)+2)^2*‖deriv (deriv v) 0‖^2 := by
    rw [Hs,mul_pow,neg_sq]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs]
    gcongr
    exact Complex.abs_re_le_norm _
  have hEbound : polarPenaltyCoefficient d*(s+y)^2 ≤ μ*(∫ ξ : Ambient d, ‖V ξ‖^2) := by
    have H := hsqs.trans hcostE
    have hC : 0 ≤ polarPenaltyCoefficient d := by unfold polarPenaltyCoefficient; positivity
    have H' := mul_le_mul_of_nonneg_left H hC
    have hProd : polarPenaltyCoefficient d * (4/((d:ℝ)*((d:ℝ)+4))) = 1 := by
      unfold polarPenaltyCoefficient
      field_simp
    simpa only [← mul_assoc,hProd,one_mul] using H'
  have hObound : (d:ℝ)*y ≤ μ*(∫ ξ : Ambient d, ‖O ξ‖^2) := by
    have H := (le_div_iff₀ hD').1 hcostO
    dsimp only [y]
    convert H using 1; ring
  have hIntO := integral_mono hai hie hA
  have hIntF : (∫ ξ : Ambient d, F ‖ξ‖) =
      (∫ ξ : Ambient d, ‖E ξ‖^2)+(∫ ξ : Ambient d, ‖O ξ‖^2) := by
    simp_rw [hspl]
    exact integral_add hie hio
  have hY : y∈Set.Ici (0:ℝ) := mul_nonneg hd2.le (sq_nonneg _)
  have hInf : polarPenalty d s ≤ polarPenaltyCost d s y := by
    unfold polarPenalty
    exact (polarPenalty_isLeast d hd s).csInf_eq.trans_le
      ((polarPenalty_isLeast d hd s).2 ⟨y,hY,rfl⟩)
  have Hmain : polarPenaltyCost d s y ≤
      μ*(∫ ξ : Ambient d, ‖V ξ‖^2)+μ*(∫ ξ : Ambient d, ‖O ξ‖^2) :=
    add_le_add hEbound hObound
  apply hInf.trans (Hmain.trans _)
  rw [hIntF,mul_add]
  linarith [mul_le_mul_of_nonneg_left hIntO hμ]
end TuranConvex
