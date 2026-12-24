module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
public import TuranConvex.ManuscriptBoasKacFejerShiftedLaurentPolynomial

open Polynomial
open scoped BigOperators ComplexConjugate

namespace TuranConvex

public theorem manuscript_fejer_shifted_laurent_coefficient_in_window
    (n : ℕ) (a : ℤ → ℂ) (j : ℕ) (hj : j ≤ 2*n) :
    (manuscript_fejer_shifted_laurent_polynomial n a).coeff j = a ((j : ℤ) - (n : ℤ)) := by
  let S := Finset.Icc (-(n : ℤ)) (n : ℤ)
  let i : ℤ := (j : ℤ)-(n : ℤ)
  have hi : i ∈ S := Finset.mem_Icc.mpr ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩
  change (∑ k ∈ S, monomial ((k + (n : ℤ)).toNat) (a k)).coeff j = a i
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · have hidx : (i + (n : ℤ)).toNat = j := by dsimp [i]; omega
    rw [hidx,coeff_monomial_same]
  · intro k hk hki
    apply coeff_monomial_of_ne
    have hLo := (Finset.mem_Icc.mp hk).1
    intro hEq
    apply hki
    dsimp [i]
    omega
  · intro h
    exact (h hi).elim

public theorem manuscript_fejer_shifted_laurent_exact_degree_and_reciprocity
    (n : ℕ) (a : ℤ → ℂ) (hSym : ∀ k, a (-k) = conj (a k))
    (hLeft : a (-(n : ℤ)) ≠ 0) (hRight : a (n : ℤ) ≠ 0) :
    let Q := manuscript_fejer_shifted_laurent_polynomial n a
    Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧ Q.natDegree = 2*n ∧
      (Q.reflect (2*n)).map (starRingEnd ℂ) = Q ∧ Q.coeff n = a 0 := by
  intro Q
  have hCoeff (j : ℕ) (hj : j ≤ 2*n) : Q.coeff j = a ((j : ℤ)-(n : ℤ)) :=
    manuscript_fejer_shifted_laurent_coefficient_in_window n a j hj
  have hC₀ : Q.coeff 0 = a (-(n : ℤ)) := by
    simpa only [Nat.cast_zero,zero_sub] using hCoeff 0 (Nat.zero_le _)
  have hC₂ : Q.coeff (2*n) = a (n : ℤ) := by
    exact (hCoeff (2*n) le_rfl).trans (congrArg a (by omega))
  have hD : Q.natDegree = 2*n := le_antisymm
    (manuscript_fejer_shifted_laurent_polynomial_degree_le n a)
    (le_natDegree_of_ne_zero (fun h => hRight (hC₂.symm.trans h)))
  have hRec : (Q.reflect (2*n)).map (starRingEnd ℂ) = Q := by
    ext j
    rw [coeff_map, coeff_reflect]
    by_cases hj : j ≤ 2*n
    · rw [revAt_le hj, hCoeff _ (Nat.sub_le _ _), hCoeff _ hj]
      have hRev : (((2*n-j : ℕ) : ℤ)-(n : ℤ)) = -((j : ℤ)-(n : ℤ)) := by omega
      rw [hRev,hSym]
      exact star_star _
    · have H : 2*n < j := Nat.lt_of_not_ge hj
      simp only [revAt_eq_self_of_lt H, coeff_eq_zero_of_natDegree_lt (hD.trans_lt H),map_zero]
  have hn : n ≤ 2*n := by omega
  refine ⟨fun h => hLeft (hC₀.symm.trans (by rw [h,coeff_zero])),fun h => hLeft (hC₀.symm.trans h),hD,hRec,?_⟩
  simpa only [sub_self] using hCoeff n hn

end TuranConvex
