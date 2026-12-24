module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Span.Basic

open scoped BigOperators

namespace TuranConvex

/-- Summing weighted projection tails is exactly summing each original
orthogonal stratum with its accumulated earlier weights. The omitted
zeroth tail corresponds to the absent radial constant correction. -/
public theorem weighted_orthogonal_projection_tail_pairings
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)
    (hSym : ∀ u v, B u v=B v u)
    (p : ℕ → V) (r : ℕ) (c : ℕ → F) (g : V)
    (hOrth : ∀ i j, i<j → B (p j) (p i)=0) :
    let T := fun j:ℕ=>if j=0 then 0 else
      (∑ m∈Finset.range (r+1),if j<m then p m else 0)
    let w := fun m:ℕ=>∑ j∈Finset.range (r+1),if 0<j ∧ j<m then c j else 0
    (∑ j∈Finset.range (r+1),c j*B (T j) g)=
      (∑ m∈Finset.range (r+1),w m*B (p m) g) ∧
    (∑ j∈Finset.range (r+1),c j*B (T j) (T j))=
      (∑ m∈Finset.range (r+1),w m*B (p m) (p m)) := by
  classical
  intro T w
  let R := Finset.range (r+1)
  have hT (j : ℕ) : T j = ∑ m∈R,if 0<j ∧ j<m then p m else 0 := by
    by_cases hj:j=0
    · subst j
      simp [T]
    · have hjp : 0<j := Nat.pos_of_ne_zero hj
      simp [T,R,hj,hjp]
  have hBg (j : ℕ) (z : V) :
      B (T j) z = ∑ m∈R,if 0<j ∧ j<m then B (p m) z else 0 := by
    rw [hT,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
  have hPair (m n : ℕ) (hmn:m≠n) : B (p m) (p n)=0 := by
    rcases lt_or_gt_of_ne hmn with h|h
    · rw [hSym, hOrth _ _ h]
    · exact hOrth _ _ h
  have hBT (j m : ℕ) (hm:m∈R) :
      B (p m) (T j)=if 0<j ∧ j<m then B (p m) (p m) else 0 := by
    rw [hSym (p m) (T j),hBg]
    apply Finset.sum_eq_single m
    · intro n hn hnm
      simp only [hPair n m hnm,ite_self]
    · intro hn
      exact (hn hm).elim
  have hTT (j : ℕ) :
      B (T j) (T j)=∑ m∈R,if 0<j ∧ j<m then B (p m) (p m) else 0 := by
    rw [hBg]
    apply Finset.sum_congr rfl
    intro m hm
    rw [hBT j m hm]
    split_ifs <;> rfl
  have hSwap (z : ℕ → F) :
      (∑ j∈R,c j*(∑ m∈R,if 0<j ∧ j<m then z m else 0))=
        ∑ m∈R,w m*z m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    change (∑ j∈R,c j*(if 0<j ∧ j<m then z m else 0))=
      (∑ j∈R,if 0<j ∧ j<m then c j else 0)*z m
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  constructor
  · change (∑ j∈R,c j*B (T j) g)=_
    simp_rw [hBg]
    exact hSwap (fun m=>B (p m) g)
  · change (∑ j∈R,c j*B (T j) (T j))=_
    simp_rw [hTT]
    exact hSwap (fun m=>B (p m) (p m))

end TuranConvex
