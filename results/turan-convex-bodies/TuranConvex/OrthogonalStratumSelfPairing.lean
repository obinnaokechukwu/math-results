module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Span.Basic

open scoped BigOperators

namespace TuranConvex

/-- Each orthogonal finite stratum pairs with the reconstructed
polynomial exactly as with itself. This is the equality of the same
centre's mixed and squared spectral norm on its reference field. -/
public theorem orthogonal_stratum_self_pairing
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)
    (hSym : ∀ u v, B u v=B v u)
    (p : ℕ→V) (r : ℕ) (f : V)
    (hSum : (∑ i∈Finset.range (r+1),p i)=f)
    (hOrth : ∀ i j,i<j→B (p j) (p i)=0) :
    ∀ m≤r, B (p m) f=B (p m) (p m) := by
  intro m hm
  rw [←hSum,map_sum]
  apply Finset.sum_eq_single m
  · intro n _ hnm
    rcases lt_or_gt_of_ne hnm with h|h
    · exact hOrth n m h
    · rw [hSym]
      exact hOrth m n h
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

end TuranConvex
