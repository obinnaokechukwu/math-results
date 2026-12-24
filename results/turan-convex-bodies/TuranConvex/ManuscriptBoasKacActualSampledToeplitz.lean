module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TuranConvex.ManuscriptBoasKacSignedToeplitzDisplacementWeightedSum
import TuranConvex.ManuscriptBoasKacFixedWindowToeplitzPositivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate BigOperators Finset

namespace TuranConvex

public theorem manuscript_actual_sampled_toeplitz_laurent_nonnegative_on_unit_circle
    (φ : ℝ → ℂ) (δ : ℝ) (m : ℕ)
    (hSupp : ∀ k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ), φ (δ * (k : ℝ)) = 0)
    (hPD : ∀ (N : ℕ) (s : Fin N → ℝ) (v : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, v i * conj (v j) * φ (s i - s j)).re)
    (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (φ (δ * (k : ℝ)) * z^k).re := by
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hConj : conj z = z⁻¹ := by
    apply mul_left_cancel₀ hz₀
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, one_pow, Complex.ofReal_one, mul_inv_cancel₀ hz₀]
  let a (k : ℤ) := (φ (δ * (k : ℝ)) * z^k).re
  apply manuscript_toeplitz_finite_window_nonnegative_unweighted m a
  · intro k hk
    change (φ (δ * (k : ℝ)) * z^k).re = 0
    rw [hSupp k hk, zero_mul, Complex.zero_re]
  · intro N _
    have hTerm (i j : ℕ) :
        a ((i : ℤ) - (j : ℤ)) =
          (z^i * conj (z^j) * φ (δ * (i : ℝ) - δ * (j : ℝ))).re := by
      have hSub : δ * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) =
          δ * (i : ℝ) - δ * (j : ℝ) := by
        push_cast
        ring
      change (φ (δ * (((i : ℤ) - (j : ℤ) : ℤ) : ℝ)) * z^((i : ℤ)-(j : ℤ))).re = _
      rw [hSub, zpow_sub₀ hz₀, zpow_natCast, zpow_natCast, div_eq_mul_inv,
        map_pow, hConj, inv_pow]
      exact congrArg Complex.re (by ac_rfl)
    calc
      0 ≤ (∑ i : Fin N, ∑ j : Fin N,
        z^i.val * conj (z^j.val) * φ (δ * (i.val : ℝ) - δ * (j.val : ℝ))).re :=
        hPD N (fun i => δ * (i.val : ℝ)) (fun i => z^i.val)
      _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, a ((i : ℤ)-(j : ℤ)) := by
        rw [Complex.re_sum]
        calc
          _ = ∑ i : Fin N, ∑ j : Fin N, a ((i.val : ℤ)-(j.val : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Complex.re_sum]
            exact Finset.sum_congr rfl (fun j _ => (hTerm i.val j.val).symm)
          _ = ∑ i : Fin N, ∑ j ∈ Finset.range N, a ((i.val : ℤ)-(j : ℤ)) :=
            Finset.sum_congr rfl (fun i _ =>
              Fin.sum_univ_eq_sum_range (fun j : ℕ => a ((i.val : ℤ)-(j : ℤ))) N)
          _ = _ := Fin.sum_univ_eq_sum_range
            (fun i : ℕ => ∑ j ∈ Finset.range N, a ((i : ℤ)-(j : ℤ))) N
      _ = ∑ p ∈ (Finset.range N) ×ˢ (Finset.range N), a ((p.1 : ℤ)-(p.2 : ℤ)) :=
        (Finset.sum_product (Finset.range N) (Finset.range N)
          (fun p : ℕ × ℕ => a ((p.1 : ℤ)-(p.2 : ℤ)))).symm
      _ = _ := manuscript_toeplitz_signed_displacement_weighted_sum N a

end TuranConvex
