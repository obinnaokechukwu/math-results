module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

namespace TuranConvex

public theorem literalFourier_polarization_pointwise (z w : ℂ) :
    ‖z + w‖^2 - ‖z - w‖^2 = 4 * (z * conj w).re ∧
    ‖z + Complex.I * w‖^2 - ‖z - Complex.I * w‖^2 = 4 * (z * conj w).im := by
  have hrot : (z * conj (Complex.I * w)).re = (z * conj w).im := by
    have h : z * conj (Complex.I * w) = -((z * conj w) * Complex.I) := by
      rw [map_mul, Complex.conj_I]
      ring
    rw [h, Complex.neg_re, Complex.mul_I_re, neg_neg]
  constructor
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    ring
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, hrot]
    ring

end TuranConvex
