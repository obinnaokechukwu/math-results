module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt

open Polynomial

namespace TuranConvex

public theorem manuscript_fejer_reflect_conjugate_real_scale
    (n : ℕ) (p : Polynomial ℂ) (r : ℝ) :
    ((C (r : ℂ) * p).reflect n).map (starRingEnd ℂ) =
      C (r : ℂ) * (p.reflect n).map (starRingEnd ℂ) := by
  ext j
  simp only [Polynomial.coeff_map, Polynomial.coeff_reflect, Polynomial.coeff_C_mul, map_mul]

  rw [Complex.conj_ofReal]

public theorem manuscript_fejer_actual_sqrt_normalizes_symbolic_factor
    (n : ℕ) (Q p : Polynomial ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hQ : Q = C (lam : ℂ) * (p * (p.reflect n).map (starRingEnd ℂ))) :
    Q = (C (((Real.sqrt lam : ℝ) : ℂ)) * p) *
      ((C (((Real.sqrt lam : ℝ) : ℂ)) * p).reflect n).map (starRingEnd ℂ) := by
  rw [manuscript_fejer_reflect_conjugate_real_scale n p (Real.sqrt lam)]
  calc
    Q = C (lam : ℂ) * (p * (p.reflect n).map (starRingEnd ℂ)) := hQ
    _ = (C (((Real.sqrt lam : ℝ) : ℂ)) * C (((Real.sqrt lam : ℝ) : ℂ))) *
          (p * (p.reflect n).map (starRingEnd ℂ)) := by
      rw [← Polynomial.C_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hlam]
    _ = _ := by ac_rfl

end TuranConvex
