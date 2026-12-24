module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace TuranConvex

/-- The monic interpolation identity underlying the radial orthogonal
polynomial moment calculation. It also gives the exact partial-fraction
identity and normalization, without any orthogonal-polynomial library. -/
public theorem monic_partial_fraction_weights
    {R : Type*} [Field R]
    (n : ℕ) (a : Fin (n+1) → R) (ha : Function.Injective a)
    (N : R[X]) (hN : N.Monic) (hDeg : N.natDegree = n) :
    let B := fun k : Fin (n+1) =>
      ∏ i ∈ Finset.univ.erase k, (X-C (a i))
    let c := fun k => N.eval (a k)/(B k).eval (a k)
    N = ∑ k, C (c k)*B k ∧
    (∑ k, c k) = 1 ∧
    ∀ z : R, (∀ k, z ≠ a k) →
      (∑ k, c k/(z-a k)) =
      N.eval z/(∏ k, (z-a k)) := by
  classical
  intro B c
  have hBm (k : Fin (n+1)) : (B k).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (a i))
  have hBd (k : Fin (n+1)) : (B k).natDegree = n := by
    dsimp only [B]
    rw [natDegree_prod_of_monic (Finset.univ.erase k) (fun i => X-C (a i)) (fun i _ => monic_X_sub_C (a i))]
    simp
  have hBE (k : Fin (n+1)) (z : R) :
      (B k).eval z = ∏ i ∈ Finset.univ.erase k, (z-a i) := by
    dsimp only [B]
    rw [eval_prod]
    simp only [eval_sub,eval_X,eval_C]
  have hDen (k : Fin (n+1)) : (B k).eval (a k) ≠ 0 := by
    rw [hBE]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hi).1 ((ha h).symm))
  have hBzero (k l : Fin (n+1)) (hkl : l ≠ k) : (B k).eval (a l) = 0 := by
    rw [hBE]
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkl,Finset.mem_univ _⟩)
    exact sub_self _
  let M : R[X] := ∑ k, C (c k)*B k
  have hMD : M.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_le (c k) (B k)).trans (hBd k).le
  have hME (z:R) : M.eval z = ∑ k, c k*(B k).eval z := by
    dsimp only [M]
    change (evalRingHom z) (∑ k, C (c k)*B k) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (C (c k)*B k).eval z = _
    rw [eval_mul,eval_C]
  have hEq : N=M := by
    apply eq_of_natDegree_lt_card_of_eval_eq N M ha
    · intro l
      rw [hME,Finset.sum_eq_single l]
      · exact (div_mul_cancel₀ _ (hDen l)).symm
      · intro k _ hkl
        rw [hBzero k l (Ne.symm hkl),mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rw [Fintype.card_fin,hDeg]
      exact lt_of_le_of_lt (max_le le_rfl hMD) (Nat.lt_succ_self n)
  have hSum : (∑ k, c k) = 1 := by
    have hCoeff : M.coeff n = 1 := by
      rw [←hEq,←hDeg,hN.coeff_natDegree]
    have hBcoef (k:Fin (n+1)) : (B k).coeff n = 1 := by
      rw [←hBd k,(hBm k).coeff_natDegree]
    calc
      _ = M.coeff n := by
        dsimp only [M]
        rw [←lcoeff_apply,map_sum]
        simp only [lcoeff_apply,coeff_C_mul,hBcoef,mul_one]
      _ = _ := hCoeff
  refine ⟨hEq,hSum,?_⟩
  intro z hz
  let D := ∏ k : Fin (n+1), (z-a k)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => sub_ne_zero.mpr (hz k))
  apply (eq_div_iff hD).mpr
  rw [Finset.sum_mul,hEq,hME]
  apply Finset.sum_congr rfl
  intro k _
  have hFactor : D = (z-a k)*(B k).eval z := by
    rw [hBE]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  rw [hFactor,←mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (hz k))]

end TuranConvex
