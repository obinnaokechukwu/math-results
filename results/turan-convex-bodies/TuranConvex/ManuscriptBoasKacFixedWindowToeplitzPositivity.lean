module
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_toeplitz_finite_window_nonnegative_unweighted
    (m : ℕ) (a : ℤ → ℝ)
    (hz : ∀ k ∉ Finset.Icc (-(m : ℤ)) (m : ℤ), a k = 0)
    (h : ∀ N ≥ m, 0 ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (N-k.natAbs) • a k) :
    0 ≤ ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), a k := by
  let S := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let T : ℝ := ∑ k ∈ S, a k
  let E : ℝ := ∑ k ∈ S, (k.natAbs : ℝ) * a k
  have hn (N : ℕ) (hN : m ≤ N) : 0 ≤ (N:ℝ) * T - E := by
    let S' := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hSS : S ⊆ S' := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      apply Finset.mem_Icc.mpr
      omega
    have hRestrict :
        (∑ k ∈ S, (N-k.natAbs) • a k) = ∑ k ∈ S', (N-k.natAbs) • a k := by
      apply Finset.sum_subset hSS
      intro k _ hk
      rw [hz k hk, smul_zero]
    have hNorm (k : ℤ) (hk : k ∈ S) :
        (N-k.natAbs) • a k = (N:ℝ) * a k - (k.natAbs:ℝ) * a k := by
      have hbd := Finset.mem_Icc.mp hk
      have hAbs : k.natAbs ≤ N := by
        cases k with
        | ofNat k =>
          rw [Int.natAbs_ofNat']
          rw [Int.ofNat_eq_natCast] at hbd
          omega
        | negSucc k =>
          rw [Int.natAbs_negSucc]
          omega
      rw [nsmul_eq_mul, Nat.cast_sub hAbs, sub_mul]
    have hSum : (∑ k ∈ S, (N-k.natAbs) • a k) = (N:ℝ) * T - E := by
      calc
        _ = ∑ k ∈ S, ((N:ℝ) * a k - (k.natAbs:ℝ) * a k) :=
          Finset.sum_congr rfl hNorm
        _ = _ := by simp only [Finset.sum_sub_distrib, Finset.mul_sum, T, E]
    rw [← hSum,hRestrict]
    exact h N hN
  by_contra H
  have hNeg : T < 0 := lt_of_not_ge H
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m:ℝ) ((-E) / (-T)))
  have hmR : (m:ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hm : m ≤ N := by exact_mod_cast hmR
  have hRatio : (-E) / (-T) < (N:ℝ) := (le_max_right _ _).trans_lt hN
  have hProd : -E < (N:ℝ) * (-T) := (div_lt_iff₀ (neg_pos.mpr hNeg)).mp hRatio
  linarith only [hn N hm, hProd]

end TuranConvex
