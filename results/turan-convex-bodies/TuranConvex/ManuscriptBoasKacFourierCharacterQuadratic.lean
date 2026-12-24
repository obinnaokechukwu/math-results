module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_line_fourier_character_quadratic
    (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ) (t : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N,
      v i * conj (v j) * Complex.exp ((t * (s i - s j) : ℝ) * Complex.I)) =
      (Complex.normSq (∑ i : Fin N, v i * Complex.exp ((t * s i : ℝ) * Complex.I)) : ℂ) := by
  let z (i : Fin N) : ℂ := v i * Complex.exp ((t * s i : ℝ) * Complex.I)
  have hc (i : Fin N) : conj (Complex.exp ((t * s i : ℝ) * Complex.I)) =
      Complex.exp (((t * s i : ℝ) : ℂ) * (-Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have H (i j : Fin N) :
      v i * conj (v j) * Complex.exp ((t * (s i - s j) : ℝ) * Complex.I) =
        z i * conj (z j) := by
    unfold z
    rw [map_mul, hc]
    calc
      _ = (v i * conj (v j)) * (Complex.exp ((t * s i : ℝ) * Complex.I) *
          Complex.exp (((t * s j : ℝ) : ℂ) * (-Complex.I))) := by
        have hex :
            ((t * s i : ℝ) : ℂ) * Complex.I +
              ((t * s j : ℝ) : ℂ) * (-Complex.I) =
              ((t * (s i - s j) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [← Complex.exp_add, hex]
      _ = _ := by ring
  simp_rw [H]
  calc
    _ = (∑ i : Fin N, z i) * conj (∑ j : Fin N, z j) := by
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Complex.mul_conj _

end TuranConvex
