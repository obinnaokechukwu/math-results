module
public import TuranConvex.Interface
public import Mathlib.Analysis.Fourier.LpSpace
import TuranConvex.PlancherelCompatibility
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open MeasureTheory Filter
open scoped FourierTransform Topology
namespace TuranConvex
private theorem lp_two_norm_sq {d : ℕ} (u : Lp ℂ 2 (volume : Measure (Ambient d))) :
    ‖u‖^2 = ∫ x : Ambient d, ‖u x‖^2 := by
  have h := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
  have hh : (inner ℂ u u).re = ∫ x : Ambient d, ‖u x‖^2 := by
    rw [L2.inner_def]
    exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]))
  simpa [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using hh

private theorem integrable_real_gaussian {d : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun x : Ambient d ↦ Real.exp (-b*‖x‖^2)) := by
  have H := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=Ambient d) (b:=(b:ℂ))
    (by simpa using hb) 0 0).norm
  simpa [Complex.norm_exp,Complex.mul_re,pow_two] using H

/-- Ordinary inverse Fourier transforms of genuine Gaussian smoothings have one
almost-everywhere convergent subsequence to the Hilbert-space inverse. -/
theorem gaussian_inverse_L2_subsequence {d : ℕ} (f : Ambient d → ℂ) (h2 : MemLp f 2 volume)
    (a : ℝ) (ha : 0<a) :
    let fₙ := fun n : ℕ ↦ fun ξ : Ambient d ↦ f ξ * (Real.exp (-a * ( (n+1:ℝ)^2)⁻¹ * ‖ξ‖^2) : ℂ)
    let u := (𝓕⁻ (h2.toLp f) : Lp ℂ 2 volume)
    (∀ n, Integrable (fₙ n)) ∧
      ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ x ∂volume,
        Tendsto (fun n : ℕ ↦ (𝓕⁻ (fₙ (r n)) : Ambient d → ℂ) x) atTop (𝓝 (u x)) := by
  let b := fun n : ℕ ↦ a*((n+1:ℝ)^2)⁻¹
  let W := fun n : ℕ ↦ fun x : Ambient d ↦ Real.exp (-b n*‖x‖^2)
  let F := fun n : ℕ ↦ fun x : Ambient d ↦ f x*(W n x:ℂ)
  have hbp (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hW (n : ℕ) (x : Ambient d) : 0 < W n x := Real.exp_pos _
  have hW1 (n : ℕ) (x : Ambient d) : W n x ≤ 1 :=
    Real.exp_le_one_iff.mpr (by exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hbp n]) (sq_nonneg _))
  have hc (n : ℕ) : Continuous (W n) := by unfold W;fun_prop
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    h2.aestronglyMeasurable.mul ((Complex.continuous_ofReal.comp (hc n)).aestronglyMeasurable)
  have hn (n : ℕ) (x : Ambient d) : ‖F n x‖=‖f x‖*W n x := by
    simp [F,abs_of_pos (hW n x)]
  have hF2 (n : ℕ) : MemLp (F n) 2 volume := h2.mono (hm n) (Eventually.of_forall fun x ↦ by
    rw [hn];exact mul_le_of_le_one_right (norm_nonneg _) (hW1 n x))
  have hfsq := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have hwsq (n : ℕ) : Integrable (fun x : Ambient d ↦ (W n x)^2) := by
    convert (integrable_real_gaussian (d:=d) (b:=2*b n) (by positivity [hbp n])) using 1
    ext x
    simp only [W,pow_two,←Real.exp_add]
    congr 1;ring
  have hfi (n : ℕ) : Integrable (F n) := by
    apply ((hfsq.add (hwsq n)).const_mul (1/2:ℝ)).mono' (hm n)
    filter_upwards with x
    simp only [hn,Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖-W n x)]
  let l := h2.toLp f
  let L := fun n ↦ (hF2 n).toLp (F n)
  have hnorm (n : ℕ) : ‖L n-l‖^2 = ∫ x : Ambient d, ‖F n x-f x‖^2 := by
    rw [lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L n) l,(hF2 n).coeFn_toLp,h2.coeFn_toLp] with x hx hx₁ hx₂
    simpa only [Pi.sub_apply,L,l,hx₁,hx₂] using congrArg (fun u : ℂ ↦ ‖u‖^2) hx
  have hbd (n : ℕ) (x : Ambient d) : ‖F n x-f x‖ ≤ ‖f x‖ := by
    change ‖f x*(W n x:ℂ)-f x‖ ≤ _
    rw [← mul_sub_one,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hW1 n x))]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hW n x])
  have hWlim (x : Ambient d) : Tendsto (fun n : ℕ ↦ W n x) atTop (𝓝 1) := by
    have hT : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hb0 : Tendsto b atTop (𝓝 0) := by
      simpa [b,inv_pow,Function.comp_apply] using ((tendsto_inv_atTop_zero.comp hT).pow 2).const_mul a
    simpa only [W,Function.comp_def,neg_zero,zero_mul,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
      ((hb0.neg).mul_const (‖x‖^2))
  have hdiff (x : Ambient d) : Tendsto (fun n : ℕ ↦ ‖F n x-f x‖^2) atTop (𝓝 0) := by
    have hK := Complex.continuous_ofReal.continuousAt.tendsto.comp (hWlim x)
    simpa [F,Function.comp_def] using (((hK.const_mul (f x)).sub_const (f x)).norm).pow 2
  have hdc : Tendsto (fun n : ℕ ↦ ∫ x : Ambient d, ‖F n x-f x‖^2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F:=fun n x ↦ ‖F n x-f x‖^2) (f:=fun _ : Ambient d ↦ (0:ℝ))
      (fun x : Ambient d ↦ ‖f x‖^2)
      (fun n ↦ ((hm n).sub h2.aestronglyMeasurable).norm.pow _) hfsq
      (fun n ↦ Eventually.of_forall fun x ↦ by change ‖‖F n x-f x‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd n x) _)
      (Eventually.of_forall hdiff)
  have hL : Tendsto L atTop (𝓝 l) := by
    have hN : Tendsto (fun n : ℕ ↦ ‖L n-l‖^2) atTop (𝓝 0) := hdc.congr (fun n ↦ (hnorm n).symm)
    have hD : Tendsto (fun n : ℕ ↦ ‖L n-l‖) atTop (𝓝 0) := by
      simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hN
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hD
  have hInv : Tendsto (fun n : ℕ ↦ (𝓕⁻ (L n) : Lp ℂ 2 volume)) atTop (𝓝 (𝓕⁻ l)) :=
    (Lp.fourierTransformₗᵢ (Ambient d) ℂ).symm.continuous.continuousAt.tendsto.comp hL
  obtain ⟨r,hr,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hInv).exists_seq_tendsto_ae
  have hx : ∀ᵐ x ∂volume, ∀ n, (𝓕⁻ (F n) : Ambient d → ℂ) x=(𝓕⁻ (L n) : Lp ℂ 2 volume) x :=
    ae_all_iff.mpr (fun n ↦ (fourier_integrals_eq_L2_ae (F n) (hfi n) (hF2 n)).2)
  have ht' : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ (𝓕⁻ (F (r n)) : Ambient d → ℂ) x) atTop (𝓝 ((𝓕⁻ l : Lp ℂ 2 volume) x)) := by
    filter_upwards [hx,ht] with x hx ht
    exact ht.congr (fun n ↦ (hx (r n)).symm)
  refine ⟨?_,r,hr,?_⟩
  · intro n;simpa only [F,W,b,neg_mul] using hfi n
  · simpa only [F,W,b,l,neg_mul] using ht'
end TuranConvex
