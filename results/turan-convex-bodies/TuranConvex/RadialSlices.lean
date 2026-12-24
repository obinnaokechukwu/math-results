module
public import TuranConvex.Interface
import all TuranConvex.Interface
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex
private noncomputable def halfRoot (z : ℂ) : ℂ := z^(1/2:ℂ)

private theorem halfRoot_sq (z : ℂ) : halfRoot z ^ 2 = z := by
  by_cases hz : z=0
  · rw [hz,halfRoot,Complex.zero_cpow (by norm_num : (1/2:ℂ) ≠ 0),zero_pow two_ne_zero]
  · rw [halfRoot,pow_two,←Complex.cpow_add _ _ hz]
    norm_num

private theorem even_descend_square (a : ℂ → ℂ) (ha : Differentiable ℂ a) (he : ∀ z,a (-z)=a z) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ ∀ z : ℂ, A (z^2)=a z := by
  let A := a ∘ halfRoot
  have hs (z w : ℂ) (hw : w^2=z) : A z = a w := by
    change a (halfRoot z)=a w
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((halfRoot_sq z).trans hw.symm) with h | h
    · rw [h]
    · rw [h,he]
  have hoff (z : ℂ) (hz : z≠0) : DifferentiableAt ℂ A z := by
    let Q := fun t : ℂ ↦ halfRoot z * halfRoot (t/z)
    have hQ : DifferentiableAt ℂ Q z := by
      have hd : DifferentiableAt ℂ (fun t : ℂ ↦ t/z) z := by fun_prop
      exact (hd.cpow_const (c:=1/2) (by simp [hz])).const_mul _
    have hA : A=a ∘ Q := by
      ext t
      apply hs
      simp only [Q,mul_pow,halfRoot_sq]
      field_simp
    rw [hA]
    exact (ha _).comp z hQ
  have hc0 : ContinuousAt A 0 := (ha.continuous.continuousAt).comp (Complex.continuousAt_cpow_const_of_re_pos
    (z:=0) (w:=1/2) (Or.inl (by simp)) (by norm_num [Complex.div_re]))
  have hc : Continuous A := continuous_iff_continuousAt.mpr (fun z ↦ by
    by_cases hz : z=0
    · simpa [hz] using hc0
    · exact (hoff z hz).continuousAt)
  refine ⟨A,fun z ↦ ?_,fun z ↦ hs _ z rfl⟩
  by_cases hz : z=0
  · subst z
    exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
      (s:={0}) (R:=1) (Set.countable_singleton (0:ℂ)) hc.continuousOn
      (fun t ht ↦ hoff t (by simpa using ht.2)) (by norm_num)).analyticAt.differentiableAt
  · exact hoff z hz

private theorem square_root_im_le (z w : ℂ) (b : ℝ) (hb : 0≤b) (hw : w^2 = z^2+(b:ℂ)) :
    |w.im|≤|z.im| := by
  have hN : ‖w‖^2 ≤ ‖z‖^2+b := by
    rw [←norm_pow,hw]
    exact (norm_add_le _ _).trans_eq (by simp [abs_of_nonneg hb])
  have hRe : w.re^2-w.im^2=z.re^2-z.im^2+b := by
    simpa [pow_two,Complex.mul_re] using congrArg Complex.re hw
  have hW := Complex.sq_norm_sub_sq_re w
  have hZ := Complex.sq_norm_sub_sq_re z
  apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,sq_abs]
  linarith

private theorem odd_dslope_even (f : ℂ → ℂ) (hf : ∀ z,f (-z)=-(f z)) (h0 : f 0=0) :
    ∀ z : ℂ, dslope f 0 (-z)=dslope f 0 z := by
  intro z
  by_cases hz : z=0
  · simp [hz]
  · rw [dslope_of_ne _ (neg_ne_zero.mpr hz),dslope_of_ne _ hz]
    simp [slope,hf,h0,smul_eq_mul]

private theorem signed_integral_weight {g : ℝ → ℂ} (hgi : Integrable g) (hs : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (k : ℝ → ℂ) (hk : Continuous k) (M : ℝ) (h : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖k t‖≤M) :
    Integrable (fun t ↦ g t*k t) ∧ ‖∫ t, g t*k t‖ ≤ M*(∫ t : ℝ, ‖g t‖) := by
  have hg0 : ∀ t ∉ Set.Icc (-1:ℝ) 1, g t=0 :=
    Function.support_subset_iff'.mp ((subset_tsupport g).trans hs)
  have hb (t : ℝ) : ‖g t*k t‖ ≤ M*‖g t‖ := by
    by_cases ht : t ∈ Set.Icc (-1:ℝ) 1
    · rw [norm_mul,mul_comm M];exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)
    · simp [hg0 t ht]
  have hi := (hgi.norm.const_mul M).mono' (hgi.aestronglyMeasurable.mul hk.aestronglyMeasurable)
    (Eventually.of_forall hb)
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [←integral_const_mul]
  exact integral_mono hi.norm (hgi.norm.const_mul M) hb

private noncomputable def angularLineKernel (w : ℂ) (t : ℝ) : ℂ := Complex.exp (-Complex.I*w*t)

private theorem norm_angularLineKernel_le (w : ℂ) (t : ℝ) (ht : |t|≤1) :
    ‖angularLineKernel w t‖ ≤ Real.exp |w.im| := by
  rw [angularLineKernel,Complex.norm_exp,Real.exp_le_exp]
  have h : (-Complex.I*w*t).re=w.im*t := by simp [Complex.mul_re,Complex.mul_im]
  rw [h]
  calc
    _ ≤ |w.im*t| := le_abs_self _
    _ = |w.im| * |t| := abs_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) ht

private theorem norm_angularLineKernel_diffQuot (w : ℂ) (hw : w≠0) (t : ℝ) (ht : |t|≤1) :
    ‖(angularLineKernel w t-angularLineKernel (-w) t)/(2*w)‖ ≤ Real.exp |w.im| := by
  let D : ℂ := -Complex.I*w*t
  let E := fun s : ℝ ↦ Complex.exp (D*s)
  have hc : Continuous E := by unfold E;fun_prop
  have hder (s : ℝ) : HasDerivAt E (D*E s) s := by
    have h := (Complex.hasDerivAt_exp (D*(s:ℂ))).comp (s:ℂ) ((hasDerivAt_id (s:ℂ)).const_mul D)
    simpa [E,Function.comp_def,mul_comm] using h.comp_ofReal
  have hi : IntervalIntegrable (fun s : ℝ ↦ D*E s) volume (-1) 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have HF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s) hi
  rw [intervalIntegral.integral_const_mul] at HF
  have heq : (angularLineKernel w t-angularLineKernel (-w) t)/(2*w) =
      (-Complex.I*(t:ℂ)/2)*(∫ s : ℝ in (-1:ℝ)..1, E s) := by
    have hg : angularLineKernel w t-angularLineKernel (-w) t = E 1-E (-1) := by
      simp [angularLineKernel,E,D,Complex.ofReal_neg]
    rw [hg,←HF];dsimp [D];field_simp
  have hInt : ‖∫ s : ℝ in (-1:ℝ)..1, E s‖ ≤ Real.exp |w.im| * 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(-1:ℝ)) (b:=1) (C:=Real.exp |w.im|) ?_).trans ?_
    · intro s hs
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hs
      have hS : |s|≤1 := abs_le.mpr ⟨hs.1.le,hs.2⟩
      have H := norm_angularLineKernel_le w (t*s) (by rw [abs_mul]; nlinarith [mul_le_of_le_one_right (abs_nonneg t) hS])
      simpa [E,D,angularLineKernel,Complex.ofReal_mul,mul_assoc] using H
    · norm_num
  rw [heq,norm_mul,norm_div]
  have hnorm : ‖-Complex.I*(t:ℂ)‖=|t| := by simp
  rw [hnorm,show ‖(2:ℂ)‖=2 by norm_num]
  calc
    _ ≤ |t| / 2*(Real.exp |w.im| * 2) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = Real.exp |w.im| * |t| := by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le ht

private theorem literal_entire_bounds (g : ℝ → ℂ) (hgi : Integrable g)
    (hg : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (hc : Differentiable ℂ (fun z : ℂ ↦ ∫ t : ℝ, g t*angularLineKernel z t)) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t*angularLineKernel z t
    let C := ∫ t : ℝ, ‖g t‖
    ∀ z : ℂ, ‖(c z+c (-z))/2‖≤C*Real.exp |z.im| ∧
      ‖dslope (fun z : ℂ ↦ (c z-c (-z))/2) 0 z‖≤C*Real.exp |z.im| := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t*angularLineKernel z t
  let C := ∫ t : ℝ, ‖g t‖
  let o := fun z : ℂ ↦ (c z-c (-z))/2
  have hC : 0≤C := integral_nonneg fun _ ↦ norm_nonneg _
  have hci (z : ℂ) : Integrable (fun t : ℝ ↦ g t*angularLineKernel z t) ∧ ‖c z‖≤C*Real.exp |z.im| := by
    simpa [c,C,mul_comm] using signed_integral_weight hgi hg (angularLineKernel z) (by unfold angularLineKernel;fun_prop)
      (Real.exp |z.im|) (fun t ht ↦ norm_angularLineKernel_le z t (abs_le.mpr ht))
  have ho : Differentiable ℂ o := by unfold o;fun_prop
  have hbound : ∀ z : ℂ, ‖dslope o 0 z‖≤C*Real.exp |z.im| := by
    have hQ : Continuous (dslope o 0) := by
      apply continuous_iff_continuousAt.mpr; intro z
      by_cases hz : z=0
      · subst z;exact continuousAt_dslope_same.mpr (ho 0)
      · exact (continuousAt_dslope_of_ne hz).mpr ho.continuous.continuousAt
    have hclosed : IsClosed {z : ℂ | ‖dslope o 0 z‖≤C*Real.exp |z.im|} :=
      isClosed_le hQ.norm (continuous_const.mul (Real.continuous_exp.comp Complex.continuous_im.abs))
    have hsub : ({0}ᶜ : Set ℂ) ⊆ {z : ℂ | ‖dslope o 0 z‖≤C*Real.exp |z.im|} := by
      intro z hz
      have hn : z≠0 := hz
      have hk : Continuous (fun t : ℝ ↦ (angularLineKernel z t-angularLineKernel (-z) t)/(2*z)) := by
        unfold angularLineKernel;fun_prop
      have h := (signed_integral_weight hgi hg _ hk (Real.exp |z.im|)
        (fun t ht ↦ norm_angularLineKernel_diffQuot z hn t (abs_le.mpr ht))).2
      have hi : dslope o 0 z =
          ∫ t : ℝ, g t*((angularLineKernel z t-angularLineKernel (-z) t)/(2*z)) := by
        rw [dslope_of_ne _ hn]
        simp only [slope,sub_zero,smul_eq_mul,vsub_eq_sub,o,c,neg_zero,sub_self,zero_div]
        calc
          _ = ((∫ t : ℝ, g t*angularLineKernel z t)-(∫ t : ℝ, g t*angularLineKernel (-z) t))/(2*z) := by ring
          _ = _ := by
            rw [←integral_sub (hci z).1 (hci (-z)).1,←integral_div]
            apply integral_congr_ae;filter_upwards with t;ring
      change ‖dslope o 0 z‖≤_
      rw [hi]; simpa only [C,mul_comm] using h
    have H := closure_minimal hsub hclosed
    rw [(dense_compl_singleton (0:ℂ)).closure_eq] at H
    exact fun z ↦ H (Set.mem_univ z)
  change ∀ z, ‖(c z+c (-z))/2‖≤C*Real.exp |z.im| ∧ ‖dslope o 0 z‖≤C*Real.exp |z.im|
  intro z
  refine ⟨?_,hbound z⟩
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num,div_le_iff₀ (by norm_num)]
  have hm := (hci (-z)).2
  rw [Complex.neg_im,abs_neg] at hm
  exact (norm_add_le _ _).trans (by linarith [(hci z).2])

/-- The actual even radial and odd first-harmonic fields of a compactly supported
angular Fourier integral have entire transverse extensions of uniform type one. -/
theorem actual_radial_profiles_typeOne_slices {d : ℕ} (g : ℝ → ℂ) (hgi : Integrable g)
    (hg : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (hc : Differentiable ℂ (fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t))) :
    let c := fun z : ℂ ↦ ∫ t : ℝ, g t*Complex.exp (-Complex.I*z*t)
    let ce := fun z : ℂ ↦ (c z+c (-z))/2
    let co := fun z : ℂ ↦ (c z-c (-z))/2
    let F₀ := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
    let F₁ := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*co (‖ξ‖:ℂ)/(‖ξ‖:ℂ)
    let C := ∫ t : ℝ, ‖g t‖
    Continuous F₀ ∧ (∀ i, Continuous (F₁ i)) ∧
      ∀ θ : Ambient d, ‖θ‖=1 → ∀ y : Ambient d, inner ℝ θ y=0 →
        (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F₀ (r • θ+y)) ∧
          ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) ∧
        (∀ i : Fin d, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F₁ i (r • θ+y)) ∧
          ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) := by
  let c := fun z : ℂ ↦ ∫ t : ℝ, g t*angularLineKernel z t
  let E := fun z : ℂ ↦ (c z+c (-z))/2
  let O := fun z : ℂ ↦ (c z-c (-z))/2
  let Q := dslope O 0
  let C := ∫ t : ℝ, ‖g t‖
  have hC : 0≤C := integral_nonneg fun _ ↦ norm_nonneg _
  have hdc : Differentiable ℂ c := hc
  have hE : Differentiable ℂ E := by unfold E;fun_prop
  have hO : Differentiable ℂ O := by unfold O;fun_prop
  have ho0 : O 0=0 := by simp [O]
  have hEE (z : ℂ) : E (-z)=E z := by simp [E,add_comm]
  have hOO (z : ℂ) : O (-z)=-(O z) := by simp [O];ring
  have hQ : Differentiable ℂ Q := fun z ↦
    (((Complex.analyticAt_iff_eventually_differentiableAt).2 (Eventually.of_forall hO)).dslope 0).differentiableAt
  obtain ⟨A,hA,hAsq⟩ := even_descend_square E hE hEE
  obtain ⟨B,hB,hBsq⟩ := even_descend_square Q hQ (odd_dslope_even O hOO ho0)
  have hbound : ∀ z : ℂ, ‖E z‖≤C*Real.exp |z.im| ∧ ‖Q z‖≤C*Real.exp |z.im| :=
    literal_entire_bounds g hgi hg hc
  let F₀ := fun ξ : Ambient d ↦ E (‖ξ‖:ℂ)
  let F₁ := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*O (‖ξ‖:ℂ)/(‖ξ‖:ℂ)
  have heq (i : Fin d) (ξ : Ambient d) : (ξ i:ℂ)*Q (‖ξ‖:ℂ)=F₁ i ξ := by
    by_cases hn : ξ=0
    · simp [hn,F₁]
    · have hn' : (‖ξ‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr hn)
      simp only [Q,F₁,dslope_of_ne _ hn',slope,sub_zero,ho0,vsub_eq_sub,smul_eq_mul]
      ring
  have hc₀ : Continuous F₀ := hE.continuous.comp (Complex.continuous_ofReal.comp continuous_norm)
  have hc₁ (i : Fin d) : Continuous (F₁ i) := by
    rw [←show (fun ξ : Ambient d ↦ (ξ i:ℂ)*Q (‖ξ‖:ℂ))=F₁ i from funext (heq i)]
    have hk : Continuous (fun ξ : Ambient d ↦ (ξ i:ℂ)) := Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    exact hk.mul (hQ.continuous.comp (Complex.continuous_ofReal.comp continuous_norm))
  change Continuous F₀ ∧ (∀ i, Continuous (F₁ i)) ∧ _
  refine ⟨hc₀,hc₁,?_⟩
  intro θ hθ y hy
  let P := fun z : ℂ ↦ z^2+((‖y‖^2:ℝ):ℂ)
  have hp : Differentiable ℂ P := by unfold P;fun_prop
  have hN (r : ℝ) : ‖r • θ+y‖^2=r^2+‖y‖^2 := by
    rw [norm_add_sq_real,inner_smul_left_eq_smul,hy,norm_smul,hθ]
    simp [Real.norm_eq_abs,sq_abs]
  have hR (r : ℝ) : ((‖r • θ+y‖:ℝ):ℂ)^2=P r := by
    dsimp [P]
    exact_mod_cast hN r
  have hAI (z : ℂ) : ‖A (P z)‖≤C*Real.exp |z.im| := by
    let w := halfRoot (P z)
    have hw : w^2=P z := halfRoot_sq _
    have him : |w.im|≤|z.im| := square_root_im_le _ _ _ (sq_nonneg _) hw
    rw [←hw,hAsq]
    exact (hbound w).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) hC)
  have hBI (z : ℂ) : ‖B (P z)‖≤C*Real.exp |z.im| := by
    let w := halfRoot (P z)
    have hw : w^2=P z := halfRoot_sq _
    have him : |w.im|≤|z.im| := square_root_im_le _ _ _ (sq_nonneg _) hw
    rw [←hw,hBsq]
    exact (hbound w).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) hC)
  constructor
  · refine ⟨A ∘ P,hA.comp hp,?_,?_⟩
    · intro r
      change A (P r)=E (‖r • θ+y‖:ℂ)
      rw [←hR,hAsq]
    · intro z
      apply (hAI z).trans
      have H : 1≤1+‖y‖+‖z‖ := by linarith [norm_nonneg y,norm_nonneg z]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left H hC)
        (Real.exp_pos _).le
  · intro i
    let G := fun z : ℂ ↦ ((θ i:ℂ)*z+(y i:ℂ))*B (P z)
    have hbp := hB.comp hp
    refine ⟨G,by unfold G;fun_prop,?_,?_⟩
    · intro r
      change G r=F₁ i (r • θ+y)
      rw [←heq]
      dsimp only [G]
      rw [←hR,hBsq]
      congr 1
      simp [PiLp.add_apply,PiLp.smul_apply,mul_comm]
    · intro z
      have ht : ‖(θ i:ℂ)‖≤1 := by simpa [hθ] using PiLp.norm_apply_le θ i
      have hy' : ‖(y i:ℂ)‖≤‖y‖ := by simpa using PiLp.norm_apply_le y i
      have hcord : ‖(θ i:ℂ)*z+(y i:ℂ)‖≤‖z‖+‖y‖ := (norm_add_le _ _).trans
        (add_le_add (by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) ht) hy')
      change ‖((θ i:ℂ)*z+(y i:ℂ))*B (P z)‖≤_
      rw [norm_mul]
      apply (mul_le_mul hcord (hBI z) (norm_nonneg _) (by positivity)).trans
      calc
        _ = C*(‖z‖+‖y‖)*Real.exp |z.im| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : ‖z‖+‖y‖ ≤ 1+‖y‖+‖z‖) hC) (Real.exp_pos _).le

/-- The analytic slice part of the type-one argument depends only on the
true even transform and the removable odd quotient bounds. -/
theorem radial_profiles_typeOne_slices_of_entire_bounds {d : ℕ} (c : ℂ → ℂ)
    (hdc : Differentiable ℂ c) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, ‖(c z+c (-z))/2‖ ≤ C*Real.exp |z.im| ∧
      ‖dslope (fun z : ℂ ↦ (c z-c (-z))/2) 0 z‖ ≤ C*Real.exp |z.im|) :
    let ce := fun z : ℂ ↦ (c z+c (-z))/2
    let co := fun z : ℂ ↦ (c z-c (-z))/2
    let F₀ := fun ξ : Ambient d ↦ ce (‖ξ‖:ℂ)
    let F₁ := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*co (‖ξ‖:ℂ)/(‖ξ‖:ℂ)
    Continuous F₀ ∧ (∀ i, Continuous (F₁ i)) ∧
      ∀ θ : Ambient d, ‖θ‖=1 → ∀ y : Ambient d, inner ℝ θ y=0 →
        (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F₀ (r • θ+y)) ∧
          ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) ∧
        (∀ i : Fin d, ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ r : ℝ, G r=F₁ i (r • θ+y)) ∧
          ∀ z : ℂ, ‖G z‖ ≤ C*(1+‖y‖+‖z‖)*Real.exp |z.im|) := by
  let E := fun z : ℂ ↦ (c z+c (-z))/2
  let O := fun z : ℂ ↦ (c z-c (-z))/2
  let Q := dslope O 0
  have hE : Differentiable ℂ E := by unfold E;fun_prop
  have hO : Differentiable ℂ O := by unfold O;fun_prop
  have ho0 : O 0=0 := by simp [O]
  have hEE (z : ℂ) : E (-z)=E z := by simp [E,add_comm]
  have hOO (z : ℂ) : O (-z)=-(O z) := by simp [O];ring
  have hQ : Differentiable ℂ Q := fun z ↦
    (((Complex.analyticAt_iff_eventually_differentiableAt).2 (Eventually.of_forall hO)).dslope 0).differentiableAt
  obtain ⟨A,hA,hAsq⟩ := even_descend_square E hE hEE
  obtain ⟨B,hB,hBsq⟩ := even_descend_square Q hQ (odd_dslope_even O hOO ho0)
  let F₀ := fun ξ : Ambient d ↦ E (‖ξ‖:ℂ)
  let F₁ := fun (i : Fin d) (ξ : Ambient d) ↦ (ξ i:ℂ)*O (‖ξ‖:ℂ)/(‖ξ‖:ℂ)
  have heq (i : Fin d) (ξ : Ambient d) : (ξ i:ℂ)*Q (‖ξ‖:ℂ)=F₁ i ξ := by
    by_cases hn : ξ=0
    · simp [hn,F₁]
    · have hn' : (‖ξ‖:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr hn)
      simp only [Q,F₁,dslope_of_ne _ hn',slope,sub_zero,ho0,vsub_eq_sub,smul_eq_mul]
      ring
  have hc₀ : Continuous F₀ := hE.continuous.comp (Complex.continuous_ofReal.comp continuous_norm)
  have hc₁ (i : Fin d) : Continuous (F₁ i) := by
    rw [←show (fun ξ : Ambient d ↦ (ξ i:ℂ)*Q (‖ξ‖:ℂ))=F₁ i from funext (heq i)]
    have hk : Continuous (fun ξ : Ambient d ↦ (ξ i:ℂ)) := Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    exact hk.mul (hQ.continuous.comp (Complex.continuous_ofReal.comp continuous_norm))
  change Continuous F₀ ∧ (∀ i, Continuous (F₁ i)) ∧ _
  refine ⟨hc₀,hc₁,?_⟩
  intro θ hθ y hy
  let P := fun z : ℂ ↦ z^2+((‖y‖^2:ℝ):ℂ)
  have hp : Differentiable ℂ P := by unfold P;fun_prop
  have hN (r : ℝ) : ‖r • θ+y‖^2=r^2+‖y‖^2 := by
    rw [norm_add_sq_real,inner_smul_left_eq_smul,hy,norm_smul,hθ]
    simp [Real.norm_eq_abs,sq_abs]
  have hR (r : ℝ) : ((‖r • θ+y‖:ℝ):ℂ)^2=P r := by
    dsimp [P]
    exact_mod_cast hN r
  have hAI (z : ℂ) : ‖A (P z)‖≤C*Real.exp |z.im| := by
    let w := halfRoot (P z)
    have hw : w^2=P z := halfRoot_sq _
    have him : |w.im|≤|z.im| := square_root_im_le _ _ _ (sq_nonneg _) hw
    rw [←hw,hAsq]
    exact (hbound w).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) hC)
  have hBI (z : ℂ) : ‖B (P z)‖≤C*Real.exp |z.im| := by
    let w := halfRoot (P z)
    have hw : w^2=P z := halfRoot_sq _
    have him : |w.im|≤|z.im| := square_root_im_le _ _ _ (sq_nonneg _) hw
    rw [←hw,hBsq]
    exact (hbound w).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) hC)
  constructor
  · refine ⟨A ∘ P,hA.comp hp,?_,?_⟩
    · intro r
      change A (P r)=E (‖r • θ+y‖:ℂ)
      rw [←hR,hAsq]
    · intro z
      apply (hAI z).trans
      have H : 1≤1+‖y‖+‖z‖ := by linarith [norm_nonneg y,norm_nonneg z]
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left H hC)
        (Real.exp_pos _).le
  · intro i
    let G := fun z : ℂ ↦ ((θ i:ℂ)*z+(y i:ℂ))*B (P z)
    have hbp := hB.comp hp
    refine ⟨G,by unfold G;fun_prop,?_,?_⟩
    · intro r
      change G r=F₁ i (r • θ+y)
      rw [←heq]
      dsimp only [G]
      rw [←hR,hBsq]
      congr 1
      simp [PiLp.add_apply,PiLp.smul_apply,mul_comm]
    · intro z
      have ht : ‖(θ i:ℂ)‖≤1 := by simpa [hθ] using PiLp.norm_apply_le θ i
      have hy' : ‖(y i:ℂ)‖≤‖y‖ := by simpa using PiLp.norm_apply_le y i
      have hcord : ‖(θ i:ℂ)*z+(y i:ℂ)‖≤‖z‖+‖y‖ := (norm_add_le _ _).trans
        (add_le_add (by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) ht) hy')
      change ‖((θ i:ℂ)*z+(y i:ℂ))*B (P z)‖≤_
      rw [norm_mul]
      apply (mul_le_mul hcord (hBI z) (norm_nonneg _) (by positivity)).trans
      calc
        _ = C*(‖z‖+‖y‖)*Real.exp |z.im| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : ‖z‖+‖y‖ ≤ 1+‖y‖+‖z‖) hC) (Real.exp_pos _).le

end TuranConvex
