module
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

namespace TuranLiteralPoisson

@[expose] public noncomputable def damped1D (a w x : ℝ) : ℂ :=
  (Real.exp (-a * |x|) : ℂ) * Complex.exp (↑(-w * x) * Complex.I)

public theorem damped1D_phase (a w x : ℝ) (hx : 0 ≤ x) :
    damped1D a w x = Complex.exp (-((a : ℂ) + (w : ℂ) * Complex.I) * (x : ℂ)) ∧
    damped1D a w (-x) = Complex.exp (-((a : ℂ) - (w : ℂ) * Complex.I) * (x : ℂ)) := by
  constructor
  · unfold damped1D
    rw [abs_of_nonneg hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  · unfold damped1D
    rw [abs_neg, abs_of_nonneg hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring

public theorem cauchy_weight_rational_pair (a w : ℝ) (ha : 0 < a) :
    1 / ((a : ℂ) + (w : ℂ) * Complex.I) +
      1 / ((a : ℂ) - (w : ℂ) * Complex.I) =
      ((2 * a / (a ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  let c : ℂ := (a : ℂ) + (w : ℂ) * Complex.I
  let e : ℂ := (a : ℂ) - (w : ℂ) * Complex.I
  have hc : c.re = a := by simp [c, Complex.add_re, Complex.mul_re]
  have he : e.re = a := by simp [e, Complex.sub_re, Complex.mul_re]
  have hc0 : c ≠ 0 := by
    intro hz
    exact ha.ne' (by simpa [hz] using hc.symm)
  have he0 : e ≠ 0 := by
    intro hz
    exact ha.ne' (by simpa [hz] using he.symm)
  change 1 / c + 1 / e = _
  rw [one_div_add_one_div hc0 he0, Complex.ofReal_div]
  have hs : c + e = ((2 * a : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, show ((2 : ℝ) : ℂ) = 2 by norm_num]
    dsimp only [c, e]
    ring
  have hp : c * e = ((a ^ 2 + w ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_pow]
    dsimp only [c, e]
    calc
      _ = (a : ℂ)^2 - (w : ℂ)^2 * Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hs, hp]
end TuranLiteralPoisson
