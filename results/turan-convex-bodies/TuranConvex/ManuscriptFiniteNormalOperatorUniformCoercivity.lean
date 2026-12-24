module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Uniform coercivity of the true finite-parameter normal derivative
from explicit bounds on its fixed coefficient operators. This is
sign-independent, in a single interval for the entire family. -/
public theorem manuscript_finite_normal_operator_uniform_coercivity
    {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (L : Fin m → A → E →L[ℝ] E) (B : Fin m → ℝ)
    (hB : ∀ j, 0≤B j) (hL : ∀ j a, ‖L j a‖≤B j) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ (a : A) (v : E),
      let M := ContinuousLinearMap.id ℝ E+∑ j : Fin m, s^(j.val+1) • L j a
      ‖M v-v‖ ≤ (1/2)*‖v‖ ∧ (1/2)*‖v‖^2 ≤ inner ℝ v (M v) := by
  let T : ℝ := 1+∑ j : Fin m, B j
  have hT₀ : 0≤∑ j : Fin m, B j := Finset.sum_nonneg (fun j _ => hB j)
  have hT : 0<T := add_pos_of_pos_of_nonneg zero_lt_one hT₀
  refine ⟨min 1 ((1/2)/T),lt_min zero_lt_one (div_pos (by norm_num) hT),?_⟩
  intro s hs a v M
  have hs₁ : |s|≤1 := (hs.trans_le (min_le_left _ _)).le
  have hsT : |s| *T≤1/2 :=
    (le_div_iff₀ hT).mp (hs.trans_le (min_le_right _ _)).le
  have hh (j : Fin m) : |s^(j.val+1)|≤|s| := by
    rw [abs_pow,pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (abs_nonneg s) hs₁) (abs_nonneg s)
  have hErr : M v-v = ∑ j : Fin m, s^(j.val+1) • L j a v := by
    change v+(∑ j : Fin m, s^(j.val+1) • L j a) v-v = _
    have hSum : (∑ j : Fin m, s^(j.val+1) • L j a) v =
        ∑ j : Fin m, s^(j.val+1) • L j a v := by
      exact map_sum (ContinuousLinearMap.apply ℝ E v) _ _
    rw [hSum,add_comm v,add_sub_cancel_right]
  have hTB : (∑ j : Fin m, B j)≤T := by dsimp only [T]; linarith
  have hE : ‖M v-v‖≤(1/2)*‖v‖ := by
    rw [hErr]
    calc
      _ ≤ ∑ j : Fin m, ‖s^(j.val+1) • L j a v‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, |s| *(B j*‖v‖) := Finset.sum_le_sum (fun j _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hh j) (((L j a).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hL j a) (norm_nonneg v))) (norm_nonneg _) (abs_nonneg s))
      _ = (|s| *(∑ j : Fin m, B j))*‖v‖ := by
        simp only [← mul_assoc,Finset.sum_mul,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hTB (abs_nonneg s)).trans hsT) (norm_nonneg _)
  refine ⟨hE,?_⟩
  have hI : |inner ℝ v (M v-v)|≤‖v‖*((1/2)*‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg v))
  have hS : inner ℝ v (M v-v)=inner ℝ v (M v)-‖v‖^2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
  rw [hS] at hI
  have hJ : -(‖v‖*((1/2)*‖v‖)) ≤ inner ℝ v (M v)-‖v‖^2 := (abs_le.mp hI).1
  nlinarith only [hJ]

end TuranConvex
