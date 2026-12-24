module
public import TuranConvex.MonicPartialFractionWeights
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace TuranConvex

/-- Exact orthogonal radial polynomial coefficients for the moment law
M(i)=lam/(lam+i), normalized at the boundary t=1. The top coefficient is
nonzero and the squared Gram norm is lam/(lam+2n), derived by partial
fractions and cancellation rather than Rodrigues calculus. -/
public theorem radial_jacobi_moment_coefficients
    (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    let M := fun i : ℕ => lam/(lam+(i:ℝ))
    ∃ c : Fin (n+1) → ℝ,
      (∑ k,c k)=1 ∧ c (Fin.last n) ≠ 0 ∧
      (∀ i : ℕ, i<n → (∑ k,c k*M (k.val+i))=0) ∧
      (∑ j : Fin (n+1), c j*(∑ k,c k*M (k.val+j.val)))=lam/(lam+2*(n:ℝ)) := by
  classical
  intro M
  let a : Fin (n+1) → ℝ := fun k => -lam-(k.val:ℝ)
  let N : ℝ[X] := ∏ i : Fin n, (X - C (i.val:ℝ))
  let B (k : Fin (n+1)) : ℝ[X] := ∏ i ∈ Finset.univ.erase k, (X - C (a i))
  let c (k : Fin (n+1)) : ℝ := N.eval (a k)/(B k).eval (a k)
  let last := Fin.last n
  have hInj : Function.Injective a := by
    intro k l h
    apply Fin.ext
    dsimp only [a] at h
    have he : (k.val:ℝ)=(l.val:ℝ) := by linarith
    exact_mod_cast he
  have hN : N.Monic := by
    dsimp only [N]
    exact monic_prod_of_monic Finset.univ (fun i : Fin n => X - C (i.val:ℝ))
      (fun i _ => monic_X_sub_C (i.val:ℝ))
  have hND : N.natDegree = n := by
    dsimp only [N]
    rw [natDegree_prod_of_monic Finset.univ (fun i : Fin n => X-C (i.val:ℝ))
      (fun i _=>monic_X_sub_C (i.val:ℝ))]
    calc
      (∑ i : Fin n, (X-C (i.val:ℝ)).natDegree) = ∑ _i : Fin n, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact natDegree_X_sub_C (i.val:ℝ)
      _ = n := by simp
  obtain ⟨_,hSum,hFrac⟩ := monic_partial_fraction_weights n a hInj N hN hND
  have hNE (z : ℝ) : N.eval z = ∏ i : Fin n, (z-(i.val:ℝ)) := by
    dsimp only [N]
    rw [eval_prod]
    simp only [eval_sub,eval_X,eval_C]
  have hD (z : ℕ) (k : Fin (n+1)) : (z:ℝ) ≠ a k := by
    dsimp only [a]
    have h1 : (0:ℝ) ≤ z := Nat.cast_nonneg _
    have h2 : (0:ℝ) ≤ k.val := Nat.cast_nonneg _
    linarith
  let Den (i : ℕ) := ∏ k : Fin (n+1), (lam+(i:ℝ)+(k.val:ℝ))
  have hMoment (i : ℕ) : (∑ k : Fin (n+1),c k*M (k.val+i)) =
      lam*N.eval (i:ℝ)/Den i := by
    have hF := hFrac (i:ℝ) (hD i)
    have hDiff (k:Fin (n+1)) : (i:ℝ)-a k = lam+(i:ℝ)+(k.val:ℝ) := by
      dsimp only [a]
      ring
    simp_rw [hDiff] at hF
    change (∑ k : Fin (n+1), c k/(lam+(i:ℝ)+(k.val:ℝ))) = N.eval (i:ℝ)/Den i at hF
    calc
      _ = lam*(∑ k : Fin (n+1), c k/(lam+(i:ℝ)+(k.val:ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only [M]
        rw [Nat.cast_add]
        rw [show lam+((k.val:ℝ)+(i:ℝ)) = lam+(i:ℝ)+(k.val:ℝ) by ring]
        ring
      _ = _ := by rw [hF,div_eq_mul_inv]; dsimp only [Den]; ring
  have hOrth (i : ℕ) (hi:i<n) : (∑ k:Fin (n+1),c k*M (k.val+i))=0 := by
    rw [hMoment,hNE]
    have hz : (∏ k : Fin n, ((i:ℝ)-(k.val:ℝ)))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ ⟨i,hi⟩)
      exact sub_self _
    rw [hz,mul_zero,zero_div]
  let U := ∏ i : Fin n, (lam+(n:ℝ)+(i.val:ℝ))
  let V := ∏ i : Fin n, ((n:ℝ)-(i.val:ℝ))
  let Sgn := (-1:ℝ)^n
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ =>
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hlam (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).ne')
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr
    (by exact_mod_cast (Nat.ne_of_gt i.isLt)))
  have hSgn : Sgn ≠ 0 := pow_ne_zero _ (by norm_num)
  have hNtop : N.eval (a last)=Sgn*U := by
    rw [hNE]
    calc
      _ = ∏ i : Fin n, (-1:ℝ)*(lam+(n:ℝ)+(i.val:ℝ)) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp [a,last]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp [Sgn,U]
  have hErase : (Finset.univ : Finset (Fin (n+1))).erase last =
      (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    dsimp only [last]
    rw [Fin.univ_castSuccEmb n]
    simp
  have hBtop : (B last).eval (a last)=Sgn*V := by
    dsimp only [B]
    rw [eval_prod,hErase,Finset.prod_map]
    simp only [eval_sub,eval_X,eval_C]
    calc
      _ = ∏ i : Fin n, (-1:ℝ)*((n:ℝ)-(i.val:ℝ)) := by
        apply Finset.prod_congr rfl
        intro i _
        dsimp [a,last]
        ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [Sgn,V]
  have hNn : N.eval (n:ℝ) = V := hNE _
  have hDn : Den n = U*(lam+2*(n:ℝ)) := by
    dsimp only [Den,U]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    ring
  have hPos : lam+2*(n:ℝ)>0 := add_pos_of_pos_of_nonneg hlam (mul_nonneg zero_le_two (Nat.cast_nonneg _))
  have hctop : c last ≠ 0 := by
    dsimp only [c]
    rw [hNtop,hBtop]
    exact div_ne_zero (mul_ne_zero hSgn hU) (mul_ne_zero hSgn hV)
  have hTop : c last*(∑ k:Fin (n+1),c k*M (k.val+n)) = lam/(lam+2*(n:ℝ)) := by
    rw [hMoment]
    dsimp only [c]
    rw [hNtop,hBtop,hNn,hDn]
    field_simp [hU,hV,hSgn,hPos.ne']
  refine ⟨c,?_,hctop,hOrth,?_⟩
  · exact hSum
  · rw [Finset.sum_eq_single last]
    · simpa only [last,Fin.val_last] using hTop
    · intro j _ hj
      have hjn : j.val<n := by
        have hle : j.val≤n := Nat.le_of_lt_succ j.isLt
        rcases lt_or_eq_of_le hle with h|h
        · exact h
        · exfalso
          apply hj
          apply Fin.ext
          exact h
      rw [hOrth j.val hjn,mul_zero]
    · intro h
      exact False.elim (h (Finset.mem_univ _))

end TuranConvex
