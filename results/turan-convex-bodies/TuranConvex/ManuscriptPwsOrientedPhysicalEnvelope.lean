module
public import TuranConvex.ManuscriptPwsPositiveAxisPhase
public import TuranConvex.ManuscriptPwsPolynomialAbsorb
public import TuranConvex.ManuscriptPwsAxisWeightIntegral
public import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_product_fourth_loses_one_power
    {ι : Type*} [Fintype ι] (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (1+t+∑ j, |x j|) * (∏ j, ((1+|x j|)^4)⁻¹) ≤
      (1+t) * ∏ j, manuscript_pws_axis_weight (x j) := by
  have hp : 0 ≤ (∏ j : ι, ((1+|x j|)^4)⁻¹) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  calc
    _ ≤ ((1+t) * ∏ j : ι, (1+|x j|)) * ∏ j : ι, ((1+|x j|)^4)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (manuscript_linear_growth_absorbed_by_product Finset.univ
          (fun j => |x j|) (fun j => abs_nonneg _) t ht) hp
    _ = _ := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      let a : ℝ := 1+|x j|
      have ha : a ≠ 0 := by unfold a; positivity
      change a * (a^4)⁻¹ = (a^3)⁻¹
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 4 ha)]
      calc
        a = ((a ^ 3)⁻¹ * a ^ 3) * a := by
          rw [inv_mul_cancel₀ (pow_ne_zero 3 ha), one_mul]
        _ = (a ^ 3)⁻¹ * (a ^ 3 * a) := mul_assoc _ _ _
        _ = (a ^ 3)⁻¹ * a ^ 4 :=
          congrArg (fun z : ℝ => (a ^ 3)⁻¹ * z) (pow_succ a 3).symm

public theorem manuscript_pws_regularized_axis_envelope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℂ) → ℂ) (e : ι) (x w : ι → ℝ)
    {M C ε t : ℝ} (hM : 0 < M) (hC : 0 ≤ C)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 ≤ t)
    (hS : ∀ z : ℂ, ‖manuscript_complex_sinc z‖ ≤
      M * Real.exp |z.im| / (1 + |z.re|))
    (hA : ‖A (manuscript_pws_axis_shift e x t)‖ ≤
      (C * (1+t+∑ j, |x j|)) * Real.exp t) :
    ‖(A (manuscript_pws_axis_shift e x t) *
        manuscript_sinc_fourth_product ε (manuscript_pws_axis_shift e x t)) *
      Complex.exp ((∑ j, manuscript_pws_axis_shift e x t j * (w j : ℂ)) * Complex.I)‖ ≤
      ((C * (((M / ε)^4)^(Fintype.card ι))) * (1+t) *
        Real.exp (-(w e - 1 - 4*ε)*t)) *
        ∏ j, manuscript_pws_axis_weight (x j) := by
  let B : ℝ := ((M / ε)^4)^(Fintype.card ι)
  let Y : ℝ := 1+t+∑ j, |x j|
  let P : ℝ := ∏ j : ι, ((1+|x j|)^4)⁻¹
  have hYn : 0 ≤ Y := by
    have hh : 0 ≤ ∑ j : ι, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [Y]
    positivity
  have hab := manuscript_sinc_fourth_axis_shift_bound e x hM hε hε' ht hS
  have ha : 0 ≤ C * Y * Real.exp t := by positivity
  rw [norm_mul, norm_mul, manuscript_pws_positive_phase_axis_norm]
  calc
    _ ≤ ((C * Y * Real.exp t) * (B * Real.exp (4*ε*t) * P)) * Real.exp (-(t * w e)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hA hab (norm_nonneg _) ha) (Real.exp_nonneg _)
    _ = (C * B * Real.exp (-(w e - 1 - 4*ε)*t)) * (Y * P) := by
      have hE : Real.exp t * Real.exp (4*ε*t) * Real.exp (-(t * w e)) =
          Real.exp (-(w e - 1 - 4*ε)*t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      calc
        _ = (C * B * (Real.exp t * Real.exp (4*ε*t) * Real.exp (-(t*w e)))) * (Y * P) := by ring
        _ = _ := by rw [hE]
    _ ≤ (C * B * Real.exp (-(w e - 1 - 4*ε)*t)) *
        ((1+t) * ∏ j, manuscript_pws_axis_weight (x j)) :=
      mul_le_mul_of_nonneg_left (manuscript_pws_product_fourth_loses_one_power x ht)
        (by positivity)
    _ = _ := by ring

end TuranConvex
