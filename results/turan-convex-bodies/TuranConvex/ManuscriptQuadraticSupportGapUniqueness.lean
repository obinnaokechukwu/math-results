module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TuranConvex

/-- A tangent vector cannot have a nonzero linear component bounded by
a quadratic angular gap at a unit direction. This is the elementary
support-face uniqueness argument for the actual polynomial Gauss map. -/
public theorem manuscript_quadratic_support_gap_uniqueness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ω u : E) (hω : ‖ω‖ = 1) (hOrth : inner ℝ u ω = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hGap : ∀ θ : E, ‖θ‖ = 1 → inner ℝ u θ ≤ C*(1-inner ℝ ω θ)) :
    u = 0 := by
  by_contra hu
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hC₁ : 0 < C+1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let e : ℝ := (C+1)⁻¹
  have he : 0 < e := inv_pos.mpr hC₁
  have heC : C*e < 1 := by
    change C*(C+1)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hC₁).2 (by rw [one_mul]; exact lt_add_of_pos_right _ zero_lt_one)
  let w : E := ω+e • u
  let n := ‖w‖
  have hOrth' : inner ℝ ω u = 0 := (real_inner_comm u ω).trans hOrth
  have hww : n^2 = 1+e^2*‖u‖^2 := by
    change ‖ω+e • u‖^2 = _
    rw [norm_add_sq_real,hω,real_inner_smul_right,hOrth',mul_zero,mul_zero,add_zero,
      norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_pow,one_pow]
  have hn : 1 ≤ n := (sq_le_sq₀ zero_le_one (norm_nonneg w)).1 (by
    rw [hww,one_pow]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let θ : E := n⁻¹ • w
  have hθ : ‖θ‖ = 1 := by
    change ‖n⁻¹ • w‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn₀)]
    exact inv_mul_cancel₀ hn₀.ne'
  have hInner₁ : inner ℝ u θ = (e*‖u‖^2)/n := by
    change inner ℝ u (n⁻¹ • (ω+e • u)) = _
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,hOrth,
      real_inner_self_eq_norm_sq,zero_add,div_eq_mul_inv,mul_comm n⁻¹]
  have hInner₂ : inner ℝ ω θ = 1/n := by
    change inner ℝ ω (n⁻¹ • (ω+e • u)) = _
    rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,hOrth',mul_zero,
      real_inner_self_eq_norm_sq,hω,one_pow,add_zero,mul_one,one_div]
  have hNormGap : n-1 ≤ e^2*‖u‖^2 := by
    calc
      _ = (n-1)*1 := (mul_one _).symm
      _ ≤ (n-1)*(n+1) := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg w)) (sub_nonneg.mpr hn)
      _ = n^2-1 := by ring
      _ = _ := by rw [hww,add_sub_cancel_left]
  have hi := hGap θ hθ
  rw [hInner₁,hInner₂] at hi
  have hR : C*(1-1/n) = C*(n-1)/n := by rw [mul_div_assoc,sub_div,div_self hn₀.ne']
  rw [hR] at hi
  have him := (div_le_div_iff_of_pos_right hn₀).1 hi
  have hp : e*‖u‖^2 ≤ (C*e)*(e*‖u‖^2) := by
    calc
      _ ≤ C*(n-1) := him
      _ ≤ C*(e^2*‖u‖^2) := mul_le_mul_of_nonneg_left hNormGap hC
      _ = _ := by ring
  have hz : 0 < e*‖u‖^2 := mul_pos he (pow_pos hu₀ _)
  have hlt : (C*e)*(e*‖u‖^2) < e*‖u‖^2 := by
    simpa only [one_mul] using (mul_lt_mul_of_pos_right heC hz)
  exact (not_lt_of_ge hp) hlt

end TuranConvex
