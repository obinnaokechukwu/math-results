module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_boaskac_original_signed_samples_equal_left_grid
    (φ : ℝ → ℂ) (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (m : ℕ) (hm : 0 < m) (t : ℝ) :
    let δ : ℝ := 2/(m : ℝ)
    let z := Complex.exp ((-(δ*t) : ℝ) * Complex.I)
    (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ (δ * (k : ℝ)) * z^k) =
      ∑ j ∈ Finset.range (2*m), φ (-2+(j : ℝ)*δ) *
        Complex.exp ((-((-2+(j : ℝ)*δ)*t) : ℝ) * Complex.I) := by
  intro δ z
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hδm : δ*(m : ℝ) = 2 := div_mul_cancel₀ 2 hmR
  have hLast : φ (δ * ((m : ℤ) : ℝ)) = 0 := by
    rw [Int.cast_natCast,hδm]
    exact hZ 2 ((le_abs_self (2 : ℝ)))
  rw [← Finset.insert_right_Ico (by omega : -(m : ℤ) ≤ (m : ℤ)),
    Finset.sum_insert (by simp only [Finset.mem_Ico, lt_irrefl, and_false, not_false_eq_true]),
    hLast,zero_mul,zero_add]
  symm
  refine Finset.sum_bij (fun j _ => (j : ℤ)-(m : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i _ j _ hij
    omega
  · intro k hk
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
    let j := (k+(m : ℤ)).toNat
    have hj : j < 2*m := by dsimp only [j]; omega
    exact ⟨j,Finset.mem_range.mpr hj,by dsimp only [j]; omega⟩
  · intro j _
    let k : ℤ := (j : ℤ)-(m : ℤ)
    have hX : δ * (k : ℝ) = -2+(j : ℝ)*δ := by
      dsimp only [k]
      push_cast
      nlinarith only [hδm]
    have hExp : z^k = Complex.exp ((-(δ*(k : ℝ)*t) : ℝ) * Complex.I) := by
      rw [← Complex.exp_intCast_mul]
      congr 1
      push_cast
      ring
    change _ = φ (δ*(k : ℝ)) * z^k
    rw [hExp,hX]

end TuranConvex
