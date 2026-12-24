module
public import TuranConvex.Interface
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
import all TuranConvex.Interface
import TuranConvex.FactorCells
import TuranConvex.WeakFactor
import TuranConvex.SampleFactors
import TuranConvex.SampleLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped ComplexOrder Topology
namespace TuranConvex

private theorem interval_L2_mass (s : Set ℝ) (v : ℝ → ℂ) (hv : MemLp v 2 (volume.restrict s)) :
    ‖hv.toLp v‖^2 = ∫ x in s, ‖v x‖^2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ,L2.inner_def]
  have he : (∫ x in s, inner ℂ (hv.toLp v x) (hv.toLp v x)) = ((∫ x in s, ‖v x‖^2 : ℝ):ℂ) := by
    rw [←integral_complex_ofReal];apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl
  rw [he];rfl

private theorem halfSupport_entire_integral (g : ℝ → ℂ) (hs : tsupport g ⊆ Set.Icc (-1:ℝ) 1)
    (hm : MemLp g 2 volume) : Differentiable ℂ (fun z : ℂ ↦ ∫ x : ℝ, g x*Complex.exp (-Complex.I*z*x)) := by
  let s := Set.Icc (-1:ℝ) 1
  have hz : ∀ x ∉ s, g x=0 := Function.support_subset_iff'.mp ((subset_tsupport g).trans hs)
  have hi : Integrable g := (integrableOn_iff_integrable_of_support_subset ((subset_tsupport g).trans hs)).mp
    ((hm.restrict s).integrable (by norm_num))
  intro z₀
  let P := fun (z : ℂ) (x : ℝ) ↦ g x*Complex.exp (-Complex.I*z*x)
  let Q := fun (z : ℂ) (x : ℝ) ↦ g x*Complex.exp (-Complex.I*z*x)*((-Complex.I)*x)
  let B := Real.exp (‖z₀‖+1)
  have bound (z : ℂ) (h : z ∈ Metric.ball z₀ 1) (x : ℝ) (hx : x ∈ s) : ‖Complex.exp (-Complex.I*z*x)‖ ≤ B := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    have hx1 : ‖(x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];exact hx
    have hz1 : ‖z‖ ≤ ‖z₀‖+1 := by
      have hd := Metric.mem_ball.mp h
      rw [dist_eq_norm] at hd
      have htri := norm_add_le (z-z₀) z₀
      rw [sub_add_cancel] at htri; linarith
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx1).trans hz1
  have meas (z : ℂ) : AEStronglyMeasurable (P z) volume :=
    hi.aestronglyMeasurable.mul (show Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I*z*x)) by fun_prop).aestronglyMeasurable
  have h₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self zero_lt_one
  have hzint : Integrable (P z₀) := (hi.norm.mul_const B).mono' (meas _) (Eventually.of_forall fun x ↦ by
    by_cases hx : x∈s
    · dsimp only [P];rw [norm_mul];exact mul_le_mul_of_nonneg_left (bound _ h₀ _ hx) (norm_nonneg _)
    · simp [P,hz x hx])
  have hQ : AEStronglyMeasurable (Q z₀) volume :=
    (meas _).mul (show Continuous (fun x : ℝ ↦ (-Complex.I)*(x:ℂ)) by fun_prop).aestronglyMeasurable
  have hb : ∀ᵐ x : ℝ, ∀ z ∈ Metric.ball z₀ 1, ‖Q z x‖ ≤ ‖g x‖*B := Eventually.of_forall fun x z h ↦ by
    by_cases hx : x∈s
    · have hx1 : ‖(x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];exact hx
      simp only [Q,norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx1).trans
        (mul_le_mul_of_nonneg_left (bound _ h _ hx) (norm_nonneg _))
    · simp [Q,hz x hx]
  have hd : ∀ᵐ x : ℝ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w ↦ P w x) (Q z x) z := Eventually.of_forall fun x z _ ↦ by
    have hh := ((((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (x:ℂ)).cexp).const_mul (g x)
    convert hh using 1 <;> simp [P,Q]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall meas) hzint hQ hb (hi.norm.mul_const B) hd).2.differentiableAt

/-- The one-dimensional half-support factor on the real axis for a genuine physical PSD input. -/
theorem line_half_support_factor (u : ℝ → ℂ) (hu : Continuous u)
    (hpd : ∀ (M : ℕ) (x : Fin M → ℝ), (Matrix.of (fun i j ↦ u (x i-x j))).PosSemidef)
    (hs : ∀ x : ℝ, 2≤|x| → u x=0) :
    ∃ g : ℝ → ℂ, tsupport g ⊆ Set.Icc (-1:ℝ) 1 ∧ MemLp g 2 volume ∧
      ∀ t : ℝ, (∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) =
        ((‖∫ x : ℝ, g x*Complex.exp (-Complex.I*(t*x:ℝ))‖^2 : ℝ):ℂ) := by
  classical
  let s := Set.Icc (-1:ℝ) 1
  let a (n : ℕ) := (line_sample_factor_coefficients u hpd hs (n+1) (by omega)).choose
  have ha (n : ℕ) := (line_sample_factor_coefficients u hpd hs (n+1) (by omega)).choose_spec
  let v := fun n ↦ factorCellDensity (n+1) (a n)
  have hv (n : ℕ) := factorCellDensity_support_memLp_sq_integral (n+1) (by omega) (a n)
  have hz (n : ℕ) : ∀ x ∉ s, v n x=0 := Function.support_subset_iff'.mp ((subset_tsupport _).trans (hv n).1)
  let hl := fun n ↦ (hv n).2.1.restrict s
  let A := fun n ↦ (hl n).toLp (v n)
  have hmass (n : ℕ) : ‖A n‖^2 = (u 0).re := by
    rw [interval_L2_mass]
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall (fun x hx ↦ by rw [hz n x hx];simp))]
    exact (hv n).2.2.trans (ha n).1
  have hB (n : ℕ) : ‖A n‖ ≤ |(u 0).re|+1 := by nlinarith [sq_nonneg (‖A n‖-1),hmass n,le_abs_self (u 0).re]
  let k := fun (t x : ℝ) ↦ Complex.exp (-Complex.I*(t*x:ℝ))
  let F := fun t ↦ ∫ x : ℝ, u x*k t x
  let H := fun n t ↦ ∫ x in s, A n x*k t x
  have hH (n : ℕ) (t : ℝ) : H n t = ∫ x : ℝ, v n x*k t x := by
    calc
      _ = ∫ x in s, v n x*k t x := by
        apply integral_congr_ae;filter_upwards [(hl n).coeFn_toLp] with x hx;rw [hx]
      _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero (Eventually.of_forall (fun x hx ↦ by rw [hz n x hx,zero_mul]))
  have hlimit (t : ℝ) : Tendsto (fun n : ℕ ↦ ((‖H n t‖^2:ℝ):ℂ)) atTop (𝓝 (F t)) := by
    let C := fun n : ℕ ↦ ∫ y : ℝ in 0..1, Complex.exp (-Complex.I*(t*y/(n:ℝ):ℝ))
    have hC := (line_cell_average_tendsto_one t).comp (tendsto_add_atTop_nat 1)
    have hC' : Tendsto (fun n : ℕ ↦ ((‖C (n+1)‖^2:ℝ):ℂ)) atTop (𝓝 1) := by
      simpa [C,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hC.norm.pow 2)
    have hS := (line_sample_angular_tendsto u hu hs t).comp (tendsto_add_atTop_nat 1)
    have h := hC'.mul hS;rw [one_mul] at h
    apply h.congr
    intro n
    rw [hH,show (∫ x, v n x*k t x) = _ from factorCellDensity_angular_integral (n+1) (by omega) (a n) t]
    simp only [norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,mul_pow, Complex.ofReal_mul]
    rw [(ha n).2]; rfl
  have hreal (t : ℝ) : Tendsto (fun n : ℕ ↦ ‖H n t‖^2) atTop (𝓝 (F t).re) := by
    exact (Complex.continuous_re.continuousAt.tendsto.comp (hlimit t)).congr (fun n ↦ Complex.ofReal_re _)
  obtain ⟨g,hg,hm,hfac⟩ := halfSupport_fourier_sq_weak_limit A _ hB (fun t ↦ (F t).re) hreal
  refine ⟨g,hg,hm,fun t ↦ ?_⟩
  have he : F t = ((F t).re:ℂ) := tendsto_nhds_unique (hlimit t) (Complex.continuous_ofReal.continuousAt.tendsto.comp (hreal t))
  exact he.trans (congrArg Complex.ofReal (hfac t))

/-- Normalized entire angular factor and the exact even/odd squared split under evenness. -/
theorem normalized_entire_line_factor (u : ℝ → ℂ) (hu : Continuous u)
    (hpd : ∀ (M : ℕ) (x : Fin M → ℝ), (Matrix.of (fun i j ↦ u (x i-x j))).PosSemidef)
    (hs : ∀ x : ℝ, 2≤|x| → u x=0) (h0 : (∫ x : ℝ, u x)=1)
    (heven : ∀ t : ℝ, (∫ x : ℝ, u x*Complex.exp (-Complex.I*((-t)*x:ℝ))) =
      ∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) :
    ∃ (g : ℝ → ℂ) (c : ℂ → ℂ), tsupport g ⊆ Set.Icc (-1:ℝ) 1 ∧ MemLp g 2 volume ∧
      (∀ z : ℂ, c z = ∫ x : ℝ, g x*Complex.exp (-Complex.I*z*x)) ∧ Differentiable ℂ c ∧ c 0=1 ∧
      (∀ t : ℝ, (∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) = ((‖c t‖^2:ℝ):ℂ)) ∧
      ∀ t : ℝ, (∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) =
        ((‖(c t+c (-t))/2‖^2 + ‖(c t-c (-t))/2‖^2 : ℝ):ℂ) := by
  obtain ⟨f,hf,hfm,hfac⟩ := line_half_support_factor u hu hpd hs
  let b := ∫ x : ℝ, f x
  have hb : ‖b‖^2=1 := by
    have H := hfac 0
    simp only [zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,h0] at H
    exact_mod_cast H.symm
  have hbn : ‖b‖=1 := by nlinarith [norm_nonneg b]
  have hb0 : b≠0 := norm_ne_zero_iff.mp (by rw [hbn];norm_num)
  let g := fun x ↦ b⁻¹*f x
  let c := fun z : ℂ ↦ ∫ x : ℝ, g x*Complex.exp (-Complex.I*z*x)
  have hg : tsupport g ⊆ Set.Icc (-1:ℝ) 1 := (tsupport_mul_subset_right (f:=fun _ ↦ b⁻¹) (g:=f)).trans hf
  have hgm : MemLp g 2 volume := hfm.const_mul _
  have hc (t : ℝ) : c (t:ℂ) = b⁻¹ * ∫ x : ℝ, f x*Complex.exp (-Complex.I*(t*x:ℝ)) := by
    rw [←integral_const_mul]
    dsimp only [c,g]; congr 1;funext x;rw [Complex.ofReal_mul];ring
  have hcf (t : ℝ) : (∫ x : ℝ, u x*Complex.exp (-Complex.I*(t*x:ℝ))) = ((‖c t‖^2:ℝ):ℂ) := by
    rw [hfac,hc,norm_mul,norm_inv,hbn,inv_one,one_mul]
  have hc0 : c 0=1 := by
    have H := hc 0
    simpa [b,hb0] using H
  refine ⟨g,c,hg,hgm,fun _ ↦ rfl,halfSupport_entire_integral g hg hgm,hc0,hcf,?_⟩
  intro t
  have hpair := (hcf (-t)).symm.trans ((heven t).trans (hcf t))
  have he : ‖c (-t)‖^2=‖c t‖^2 := by exact_mod_cast hpair
  rw [hcf]
  apply congrArg Complex.ofReal
  rw [norm_div,norm_div]
  have htwo : ‖(2:ℂ)‖=(2:ℝ) := by norm_num
  rw [htwo]
  have H := parallelogram_law_with_norm ℂ (c t) (c (-t))
  nlinarith [H]
end TuranConvex
