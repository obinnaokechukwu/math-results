module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace TuranConvex

@[expose] public noncomputable def manuscript_boaskac_regularized_sample
    (φ : ℝ → ℂ) (m : ℕ) (k : ℤ) : ℂ :=
  φ ((2 / (m : ℝ)) * (k : ℝ)) + if k = 0 then ((2 / (m : ℝ) : ℝ) : ℂ) else 0

public theorem manuscript_boaskac_regularized_samples_true_window_and_symmetry
    (φ : ℝ → ℂ) (hZ : ∀ s : ℝ, 2 ≤ |s| → φ s = 0)
    (hHerm : ∀ s : ℝ, φ (-s) = conj (φ s)) (m : ℕ) (hm : 0 < m) :
    let a := manuscript_boaskac_regularized_sample φ m
    (∀ k ∉ Finset.Icc (-((m-1 : ℕ) : ℤ)) ((m-1 : ℕ) : ℤ), a k = 0) ∧
      (∀ k, a (-k) = conj (a k)) ∧
      a (0 : ℤ) = φ 0 + ((2 / (m : ℝ) : ℝ) : ℂ) := by
  intro a
  let δ : ℝ := 2/(m : ℝ)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos zero_lt_two hmR
  refine ⟨?_,?_,?_⟩
  · intro k hk
    have hk0 : k ≠ 0 := by
      intro h
      subst k
      exact hk (Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩)
    have hNi : ((m-1 : ℕ) : ℤ)+1 = m := by
      exact_mod_cast Nat.sub_add_cancel hm
    have hAbs : (m : ℝ) ≤ |(k : ℝ)| := by
      rcases not_and_or.mp (fun h => hk (Finset.mem_Icc.mpr h)) with hl | hr
      · have hki : k ≤ -(m : ℤ) := by omega
        have hkr : (k : ℝ) ≤ -(m : ℝ) := by exact_mod_cast hki
        exact (by linarith only [hkr] : (m : ℝ) ≤ -(k : ℝ)).trans (neg_le_abs _)
      · have hki : (m : ℤ) ≤ k := by omega
        have hkr : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hki
        exact hkr.trans (le_abs_self _)
    have h2 : 2 ≤ |δ * (k : ℝ)| := by
      rw [abs_mul,abs_of_pos hδ]
      exact (div_mul_cancel₀ (2 : ℝ) hmR.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hAbs hδ.le)
    change φ (δ * (k : ℝ)) + (if k = 0 then (δ : ℂ) else 0) = 0
    rw [hZ _ h2, ite_eq_right (fun h => (hk0 h).elim),add_zero]
  · intro k
    change φ (δ * ((-k : ℤ) : ℝ)) + (if -k = 0 then (δ : ℂ) else 0) =
      conj (φ (δ * (k : ℝ)) + (if k = 0 then (δ : ℂ) else 0))
    rw [Int.cast_neg, mul_neg, hHerm, map_add]
    by_cases hk : k = 0
    · subst k
      simp only [neg_zero, ite_true, Complex.conj_ofReal]
    · have hn : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ite_eq_right (fun h => (hn h).elim), ite_eq_right (fun h => (hk h).elim), map_zero]
  · change φ (δ * ((0 : ℤ) : ℝ)) + (if (0 : ℤ) = 0 then (δ : ℂ) else 0) = _
    simp only [Int.cast_zero,mul_zero,ite_true,δ]

public theorem manuscript_boaskac_laurent_center_perturbation
    (φ : ℝ → ℂ) (m n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), manuscript_boaskac_regularized_sample φ m k * z^k) =
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), φ ((2 / (m : ℝ)) * (k : ℝ)) * z^k) +
        ((2 / (m : ℝ) : ℝ) : ℂ) := by
  classical
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let δ : ℂ := ((2 / (m : ℝ) : ℝ) : ℂ)
  have h0 : (0 : ℤ) ∈ S :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have H : (∑ k ∈ S, (if k = 0 then δ else 0) * z^k) = δ := by
    rw [Finset.sum_eq_single 0]
    · simp only [ite_true,zpow_zero,mul_one]
    · intro j _ hj
      rw [ite_eq_right (fun h => (hj h).elim),zero_mul]
    · intro hn
      exact (hn h0).elim
  simp only [manuscript_boaskac_regularized_sample, add_mul, Finset.sum_add_distrib]
  exact congrArg (fun x => (∑ k ∈ S, φ ((2 / (m : ℝ)) * (k : ℝ))*z^k) + x) H

end TuranConvex
