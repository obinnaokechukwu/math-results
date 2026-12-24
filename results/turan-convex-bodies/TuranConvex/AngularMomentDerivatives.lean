module
public import TuranConvex.Interface
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import all TuranConvex.Interface
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public section
open MeasureTheory Filter
open scoped Topology
namespace TuranConvex
private noncomputable def momentAngular {d : ℕ} (g : Ambient d → ℂ)
    (θ : Ambient d) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x : Ambient d, (-Complex.I*(inner ℝ x θ:ℂ))^k *
    Complex.exp (-Complex.I*z*(inner ℝ x θ:ℂ))*g x

private theorem hasDerivAt_complex_angular_moment {d : ℕ} (g : Ambient d → ℂ)
    (hgi : Integrable g) (hgc : HasCompactSupport g) (θ : Ambient d) (k : ℕ) (z₀ : ℂ) :
    HasDerivAt (momentAngular g θ k) (momentAngular g θ (k+1) z₀) z₀ := by
  let S := tsupport g
  let A := fun x : Ambient d ↦ -Complex.I*(inner ℝ x θ:ℂ)
  let E := fun (j : ℕ) (z : ℂ) (x : Ambient d) ↦ A x^j*Complex.exp (z*A x)*g x
  have hA : Continuous A := by unfold A;fun_prop
  have hbd : BddAbove (norm ∘ A '' S) := (hgc.image hA.norm).bddAbove
  let R := max 1 (sSup (norm ∘ A '' S))
  have hR1 : 1≤R := le_max_left _ _
  have hR : 0≤R := zero_le_one.trans hR1
  have hAx (x : Ambient d) (hx : x∈S) : ‖A x‖≤R :=
    (le_csSup hbd ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  let C := Real.exp ((‖z₀‖+1)*R)
  have hC : 0≤C := (Real.exp_pos _).le
  have hg0 : ∀ x ∉ S, g x=0 := Function.support_subset_iff'.mp (subset_tsupport g)
  have hz (z : ℂ) (hz' : z ∈ Metric.ball z₀ 1) : ‖z‖≤‖z₀‖+1 := by
    have H := norm_add_le (z-z₀) z₀
    rw [sub_add_cancel] at H
    have hd := Metric.mem_ball.mp hz'
    rw [dist_eq_norm] at hd
    linarith
  have hb (j : ℕ) (z : ℂ) (hz' : z ∈ Metric.ball z₀ 1) (x : Ambient d) :
      ‖E j z x‖ ≤ (R^j*C)*‖g x‖ := by
    by_cases hx : x ∈ S
    · have hphase : ‖Complex.exp (z*A x)‖≤C := (Complex.norm_exp_le_exp_norm _).trans
        (Real.exp_le_exp.mpr (by rw [norm_mul]; exact mul_le_mul (hz z hz') (hAx x hx) (norm_nonneg _) (by positivity)))
      simp only [E,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hAx x hx) _) hphase (norm_nonneg _) (pow_nonneg hR _))
        (norm_nonneg _)
    · simp [E,hg0 x hx]
  have hmeas (j : ℕ) (z : ℂ) : AEStronglyMeasurable (E j z) volume :=
    (show Continuous (fun x : Ambient d ↦ A x^j*Complex.exp (z*A x)) by fun_prop).aestronglyMeasurable.mul
      hgi.aestronglyMeasurable
  have hi₀ : Integrable (E k z₀) := (hgi.norm.const_mul (R^k*C)).mono' (hmeas _ _)
    (Eventually.of_forall (hb k z₀ (Metric.mem_ball_self zero_lt_one)))
  have hpt (x : Ambient d) (z : ℂ) : HasDerivAt (fun w ↦ E k w x) (E (k+1) z x) z := by
    have hh := ((((hasDerivAt_id z).mul_const (A x)).cexp.const_mul (A x^k)).mul_const (g x))
    convert hh using 1
    · rfl
    · simp only [E,pow_succ,id_eq,one_mul];ring
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) (Eventually.of_forall (hmeas k)) hi₀ (hmeas (k+1) z₀)
    (Eventually.of_forall fun x z hz' ↦ hb (k+1) z hz' x)
    (hgi.norm.const_mul (R^(k+1)*C)) (Eventually.of_forall fun x z _ ↦ hpt x z)).2
  have he (j : ℕ) (z : ℂ) : (∫ x : Ambient d, E j z x)=momentAngular g θ j z := by
    apply integral_congr_ae;filter_upwards with x
    change (-Complex.I*(inner ℝ x θ:ℂ))^j * Complex.exp (z*(-Complex.I*(inner ℝ x θ:ℂ))) * g x = _
    rw [show z*(-Complex.I*(inner ℝ x θ:ℂ)) = -Complex.I*z*(inner ℝ x θ:ℂ) by ring]
  simpa only [he] using H

/-- The actual first and second real directional derivatives of the angular
transform of a compactly supported L¹ density are its exact signed moments. -/
theorem angularFourier_directional_derivatives {d : ℕ} (g : Ambient d → ℂ)
    (hgi : Integrable g) (hgc : HasCompactSupport g) (θ : Ambient d) :
    let T := fun t : ℝ ↦ angularFourier g (t • θ)
    let M := fun k : ℕ ↦ fun t : ℝ ↦
      ∫ x : Ambient d, (-(Complex.I)*(inner ℝ x θ:ℂ))^k *
        Complex.exp (-(Complex.I)*(t:ℂ)*(inner ℝ x θ:ℂ))*g x
    (∀ t : ℝ, HasDerivAt T (M 1 t) t) ∧
      (∀ t : ℝ, HasDerivAt (deriv T) (M 2 t) t) := by
  let T := fun t : ℝ ↦ angularFourier g (t • θ)
  let M := fun (k : ℕ) (t : ℝ) ↦ momentAngular g θ k (t:ℂ)
  have hT : T=M 0 := by
    funext t
    change angularFourier g (t • θ)=momentAngular g θ 0 (t:ℂ)
    unfold angularFourier momentAngular
    apply integral_congr_ae;filter_upwards with x
    simp only [pow_zero,one_mul,inner_smul_right]
    have H : -Complex.I*((t*inner ℝ x θ:ℝ):ℂ) = -Complex.I*(t:ℂ)*(inner ℝ x θ:ℂ) := by
      push_cast;ring
    exact congrArg (fun z : ℂ ↦ Complex.exp z*g x) H
  have hM (k : ℕ) (t : ℝ) : HasDerivAt (M k) (M (k+1) t) t :=
    (hasDerivAt_complex_angular_moment g hgi hgc θ k (t:ℂ)).comp_ofReal
  have hD (t : ℝ) : HasDerivAt T (M 1 t) t := by
    rw [hT]
    exact hM 0 t
  have hEq : deriv T = M 1 := funext fun t ↦ (hD t).deriv
  change (∀ t : ℝ, HasDerivAt T (M 1 t) t) ∧ (∀ t : ℝ, HasDerivAt (deriv T) (M 2 t) t)
  exact ⟨hD,fun t ↦ hEq.symm ▸ hM 1 t⟩
end TuranConvex

namespace TuranConvex

/-- The paper's actual angular Fourier moment at arbitrary real line frequency. -/
@[expose] noncomputable def angularFourierLineMoment {d : ℕ}
    (g : Ambient d → ℂ) (θ : Ambient d) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ x : Ambient d, (-Complex.I * (inner ℝ x θ : ℂ)) ^ k *
    Complex.exp (-Complex.I * (t : ℂ) * (inner ℝ x θ : ℂ)) * g x

/-- For every k, the real derivative of the kth weighted Fourier integral is
the next weighted Fourier integral, from the genuine compact-support proof. -/
theorem angularFourierLineMoment_hasDerivAt {d : ℕ} (g : Ambient d → ℂ)
    (hgi : Integrable g) (hgc : HasCompactSupport g) (θ : Ambient d) (k : ℕ) (t : ℝ) :
    HasDerivAt (angularFourierLineMoment g θ k) (angularFourierLineMoment g θ (k + 1) t) t := by
  change HasDerivAt (fun s : ℝ => momentAngular g θ k (s : ℂ))
    (momentAngular g θ (k + 1) (t : ℂ)) t
  exact (hasDerivAt_complex_angular_moment g hgi hgc θ k (t : ℂ)).comp_ofReal

end TuranConvex
