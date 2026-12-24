module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.CharZero

namespace TuranConvex

public theorem manuscript_real_line_even_odd_jet_zero
    (f : ℝ → ℂ) (hf : Function.Even f) (n : ℕ) (hn : Odd n) :
    iteratedDeriv n f 0 = 0 := by
  have hEq : (fun t : ℝ => f (-t)) = f := funext hf
  have H := iteratedDeriv_comp_neg n f (0 : ℝ)
  rw [hEq, neg_zero, hn.neg_one_pow, neg_one_smul] at H
  exact CharZero.eq_neg_self_iff.mp H

public theorem manuscript_negative_Fourier_phase_even_power (j : ℕ) :
    (-Complex.I)^(2*j) = (((-1 : ℝ)^j : ℝ) : ℂ) := by
  rw [pow_mul, neg_sq, Complex.I_sq, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]

end TuranConvex
