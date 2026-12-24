module
public import TuranConvex.ManuscriptPwsSincScaledCoordinate
public import TuranConvex.ManuscriptPwsSincFourthProduct

open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_axis_shift
    {ι : Type*} [DecidableEq ι] (e : ι) (x : ι → ℝ) (t : ℝ) : ι → ℂ :=
  fun j => (x j : ℂ) + (↑(if j = e then t else 0) : ℂ) * Complex.I

public theorem manuscript_sinc_fourth_axis_shift_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι) (x : ι → ℝ) {M ε t : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ht : 0 ≤ t)
    (hS : ∀ z : ℂ, ‖manuscript_complex_sinc z‖ ≤
      M * Real.exp |z.im| / (1 + |z.re|)) :
    ‖manuscript_sinc_fourth_product ε (manuscript_pws_axis_shift e x t)‖ ≤
      ((M / ε)^4)^(Fintype.card ι) * Real.exp (4 * ε * t) *
        ∏ j, ((1 + |x j|)^4)⁻¹ := by
  let Y (j : ι) : ℝ := if j = e then t else 0
  have hfactor (j : ι) :
      ((M / ε) * Real.exp (ε * |Y j|) / (1 + |x j|))^4 =
        ((M / ε)^4 * (if j = e then Real.exp (4 * ε * t) else 1)) *
          ((1 + |x j|)^4)⁻¹ := by
    have he : Real.exp (ε * |Y j|)^4 =
        (if j = e then Real.exp (4 * ε * t) else 1) := by
      by_cases hj : j = e
      · rw [ite_eq_left hj, show Y j = t by simp [Y, hj], abs_of_nonneg ht]
        have harg : (↑(4 : ℕ) : ℝ) * (ε*t) = 4 * ε * t := by
          simp only [Nat.cast_ofNat, mul_assoc]
        exact (Real.exp_natCast_mul 4 (ε*t)).symm.trans (congrArg Real.exp harg)
      · rw [ite_eq_right hj, show Y j = 0 by simp [Y, hj], abs_zero, mul_zero, Real.exp_zero, one_pow]
    rw [div_pow, mul_pow, div_eq_mul_inv, he]
  have hprod :
      (∏ j : ι, (((M / ε)^4 * (if j = e then Real.exp (4 * ε * t) else 1)) *
        ((1 + |x j|)^4)⁻¹)) =
      ((M / ε)^4)^(Fintype.card ι) * Real.exp (4 * ε * t) *
        ∏ j, ((1 + |x j|)^4)⁻¹ := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.prod_ite_eq']
  rw [manuscript_sinc_fourth_product, Complex.norm_prod]
  calc
    _ ≤ ∏ j : ι, ((M / ε) * Real.exp (ε * |Y j|) / (1 + |x j|))^4 := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [Complex.norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (manuscript_sinc_scaled_strip_coordinate hM hε hε' hS (x j) (Y j)) 4
    _ = _ := (Finset.prod_congr rfl (fun j _ => hfactor j)).trans hprod

end TuranConvex
