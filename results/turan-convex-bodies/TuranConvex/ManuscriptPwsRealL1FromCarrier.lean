module
public import TuranConvex.ManuscriptPwsOrientedRegularizedL1
public import TuranConvex.ManuscriptPwsOrientedPhysicalEnvelope

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_real_basis_regularized_integrable_from_carrier
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (e : Fin d) (A : (Fin d → ℂ) → ℂ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf : StronglyMeasurable f)
    {M C ε : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hS : ∀ z : ℂ, ‖manuscript_complex_sinc z‖ ≤
      M * Real.exp |z.im| / (1 + |z.re|))
    (hA : ∀ x, A (fun j => (b.repr x j : ℂ)) = f x)
    (hGrowth : ∀ x : Fin d → ℝ,
      ‖A (fun j => (x j : ℂ))‖ ≤ C * (1 + ∑ j, |x j|)) :
    Integrable (fun x => manuscript_pws_real_basis_regularizer b ε x * f x) := by
  apply manuscript_pws_real_basis_regularized_integrable_from_envelope b ε f hf
    (C * (((M / ε)^4)^(Fintype.card (Fin d))))
  intro x
  have h0 (u : Fin d → ℝ) : manuscript_pws_axis_shift e u 0 = fun j => (u j : ℂ) := by
    funext j
    simp only [manuscript_pws_axis_shift, ite_self, Complex.ofReal_zero, zero_mul, add_zero]
  let u : Fin d → ℝ := fun j => b.repr x j
  have hy : ‖A (manuscript_pws_axis_shift e u 0)‖ ≤
      (C * (1+0+∑ j, |u j|)) * Real.exp 0 := by
    rw [h0, add_zero, Real.exp_zero, mul_one]
    exact hGrowth u
  have H := manuscript_pws_regularized_axis_envelope A e u (fun _ => 0)
    hM hC hε hε' (le_refl 0) hS hy
  rw [h0] at H
  change ‖A (fun j => (b.repr x j : ℂ)) * manuscript_sinc_fourth_product ε
    (fun j => (b.repr x j : ℂ)) * Complex.exp
      ((∑ j : Fin d, (b.repr x j : ℂ) * ((0 : ℝ) : ℂ)) * Complex.I)‖ ≤ _ at H
  rw [hA x] at H
  rw [manuscript_pws_real_basis_regularizer,
    mul_comm (manuscript_sinc_fourth_product ε (fun j => (b.repr x j : ℂ))) (f x)]
  have hzero : Complex.exp ((0 : ℂ) * Complex.I) = 1 := by
    rw [zero_mul, Complex.exp_zero]
  simpa only [u, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero,
    hzero, mul_one, add_zero, Real.exp_zero] using H

end TuranConvex
