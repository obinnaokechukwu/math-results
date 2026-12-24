module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

public section

namespace TuranConvex

open Polynomial

private theorem reverse_one_complex : (1 : Polynomial ℂ).reverse = 1 := by
  simpa only [map_one] using reverse_C (1 : ℂ)

private theorem reverse_pow_complex (p : Polynomial ℂ) (n : ℕ) :
    (p ^ n).reverse = p.reverse ^ n := by
  induction n with
  | zero => simp [reverse_one_complex]
  | succ n ih => simp [pow_succ, ih]

private theorem reverse_X_sub_C_complex (z : ℂ) (hz : z ≠ 0) :
    (X - C z).reverse = C (-z) * (X - C z⁻¹) := by
  have hX : (X : Polynomial ℂ).reverse = 1 := by
    simpa [reverse_one_complex] using reverse_X_mul (1 : Polynomial ℂ)
  rw [sub_eq_add_neg, show (-C z : Polynomial ℂ) = C (-z) from (map_neg C z).symm,
    reverse_add_C, hX, natDegree_X, pow_one]
  have hneg : C (-1 : ℂ) = (-1 : Polynomial ℂ) := by
    simpa only [map_one] using map_neg (C : ℂ →+* Polynomial ℂ) (1 : ℂ)
  rw [mul_sub, ← C.map_mul, neg_mul, mul_inv_cancel₀ hz, hneg]
  ring

/-- Reversing a polynomial transports multiplicity at every nonzero reciprocal root. -/
theorem reverse_rootMultiplicity_inv (p : Polynomial ℂ) (z : ℂ) (hz : z ≠ 0) :
    p.reverse.rootMultiplicity z⁻¹ = p.rootMultiplicity z := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  let n := p.rootMultiplicity z
  change p = (X - C z) ^ n * q at hpq
  have hq : q ≠ 0 := by
    intro h
    apply hp
    simp [hpq, h]
  have hqrev : q.reverse ≠ 0 := fun h ↦ hq (reverse_eq_zero.mp h)
  have hqr : ¬ q.reverse.IsRoot z⁻¹ := by
    let inst := invertibleOfNonzero hz
    have hz' := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z q
    rw [invOf_eq_inv, eval₂_id, eval₂_id] at hz'
    intro h
    exact hndvd (dvd_iff_isRoot.mpr (hz'.mp h))
  have hlin : X - C z⁻¹ ≠ (0 : Polynomial ℂ) := (monic_X_sub_C _).ne_zero
  have hc : (-z) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  change p.reverse.rootMultiplicity z⁻¹ = n
  have hrev : p.reverse = C ((-z) ^ n) * ((X - C z⁻¹) ^ n * q.reverse) := by
    rw [hpq, reverse_mul_of_domain, reverse_pow_complex, reverse_X_sub_C_complex z hz, mul_pow,
      C.map_pow, mul_assoc]
  rw [hrev, rootMultiplicity_C_mul hc, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hlin) hqrev),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hqr, add_zero]

/-- Hermitian shifted Laurent coefficients yield a conjugate-reversal identity. -/
theorem conjReverse_eq_of_hermitian_coeff (p : Polynomial ℂ) (m : ℕ)
    (hd : p.natDegree = 2 * m)
    (hc : ∀ j : ℕ, j ≤ 2 * m → p.coeff j = star (p.coeff (2 * m - j))) :
    (p.map (starRingEnd ℂ)).reverse = p := by
  have hmap : (p.map (starRingEnd ℂ)).natDegree = 2 * m :=
    (natDegree_map_eq_of_injective star_injective p).trans hd
  ext j
  by_cases hj : j ≤ 2 * m
  · rw [coeff_reverse, hmap, revAt_le hj, coeff_map]
    exact (hc j hj).symm
  · have hj' : 2 * m < j := lt_of_not_ge hj
    have hrev : (p.map (starRingEnd ℂ)).reverse.natDegree ≤ 2 * m :=
      (reverse_natDegree_le _).trans hmap.le
    rw [coeff_eq_zero_of_natDegree_lt (hrev.trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt (hd.le.trans_lt hj')]

/-- Reciprocal conjugation pairs roots of the shifted Laurent polynomial with equal multiplicity. -/
theorem rootMultiplicity_reciprocal_conj_of_hermitian_coeff
    (p : Polynomial ℂ) (m : ℕ) (hd : p.natDegree = 2 * m)
    (hc : ∀ j : ℕ, j ≤ 2 * m → p.coeff j = star (p.coeff (2 * m - j)))
    (z : ℂ) (hz : z ≠ 0) :
    p.rootMultiplicity ((star z)⁻¹) = p.rootMultiplicity z := by
  calc
    _ = ((p.map (starRingEnd ℂ)).reverse).rootMultiplicity ((star z)⁻¹) := by
      rw [conjReverse_eq_of_hermitian_coeff p m hd hc]
    _ = (p.map (starRingEnd ℂ)).rootMultiplicity (star z) :=
      reverse_rootMultiplicity_inv _ _ (star_ne_zero.mpr hz)
    _ = _ := (eq_rootMultiplicity_map (p := p) (f := starRingEnd ℂ) star_injective z).symm

end TuranConvex
