module
public import TuranConvex.ManuscriptActualTaylorEvenMomentTarget
public import TuranConvex.ManuscriptActualCommonEvenZeroMassMomentFamily
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_Taylor_even_moment_target_zero_and_bound
    {d N : ℕ} (Z : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
    (hp : HasFPowerSeriesAt Z p 0) (hZ0 : Z 0 = 0)
    (A : ℝ) (hA : 0 ≤ A)
    (hJ : ∀ (n : ℕ) (hn : n ≤ N) (α : ManuscriptTaylorBox d N),
      ‖manuscriptTaylorHomCoeff (p n) hn α‖ ≤ A) :
    manuscriptActualTaylorEvenMomentTarget p (manuscript_zero_even_multiindex d N) = 0 ∧
      ‖(manuscriptActualTaylorEvenMomentTarget p : ManuscriptEvenMultiIndex d N → ℝ)‖ ≤
        (N.factorial : ℝ) * A := by
  classical
  constructor
  · let α := manuscript_zero_even_multiindex d N
    have hDeg : manuscriptTaylorDegree α.val = 0 := by
      change (∑ i : Fin d, ((0 : Fin (N+1)) : ℕ)) = 0
      simp
    have h0 : 0 ≤ N := Nat.zero_le N
    have hC : manuscriptTaylorHomCoeff (p 0) h0 α.val = 0 := by
      rw [manuscript_taylor_hom_coeff_eq_slot_sum]
      apply Finset.sum_eq_zero
      intro s _
      rw [hp.coeff_zero _, hZ0, Complex.zero_re]
    change manuscriptActualTaylorEvenMomentTarget p α = 0
    rw [manuscript_actual_Taylor_even_target_at_degree p α h0 hDeg]
    simp only [manuscriptActualTaylorMomentValue,hC,zero_div,mul_zero]
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hA)).2
    intro α
    let n := manuscriptTaylorDegree α.val
    have hn : n ≤ N := α.property.1
    rw [manuscript_actual_Taylor_even_target_at_degree p α hn rfl]
    let S := ((Finset.univ : Finset (Fin n → Fin d)).filter
      (fun s => manuscriptTaylorSlotIndex hn s = α.val))
    let J := manuscriptTaylorHomCoeff (p n) hn α.val
    change ‖(-1 : ℝ)^(n / 2) * (n.factorial : ℝ) * (J / (S.card : ℝ))‖ ≤
      (N.factorial : ℝ) * A
    have hF : (n.factorial : ℝ) ≤ (N.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hn)
    have hMean : ‖J / (S.card : ℝ)‖ ≤ A := by
      by_cases h0 : S.card = 0
      · rw [h0,Nat.cast_zero,div_zero,norm_zero]
        exact hA
      · have h1 : (1 : ℝ) ≤ S.card := by
          simpa only [Nat.cast_one] using
            (Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr h0) : ((1 : ℕ) : ℝ) ≤ (S.card : ℝ))
        rw [norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact (div_le_self (norm_nonneg J) h1).trans (hJ n hn α.val)
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg n.factorial)]
    exact mul_le_mul hF hMean (norm_nonneg _) (Nat.cast_nonneg _)

end TuranConvex
