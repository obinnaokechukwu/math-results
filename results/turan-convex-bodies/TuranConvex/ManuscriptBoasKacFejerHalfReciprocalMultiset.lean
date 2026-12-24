module
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Replicate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

open scoped BigOperators

namespace TuranConvex

public theorem manuscript_fejer_choose_half_reciprocal_multiset
    {A : Type*} [LinearOrder A] (τ : A → A) (hτ : Function.Involutive τ)
    (U : Multiset A) (hCount : ∀ x, U.count (τ x) = U.count x)
    (hFixed : ∀ x, τ x = x → Even (U.count x)) :
    ∃ S : Multiset A, U = S + S.map τ := by
  let c (x : A) : ℕ :=
    if τ x = x then U.count x / 2 else if x < τ x then U.count x else 0
  let S := U.toFinset.val.bind (fun x => Multiset.replicate (c x) x)
  have hS (x : A) : S.count x = c x := by
    change (U.toFinset.val.bind (fun y => Multiset.replicate (c y) y)).count x = c x
    rw [Multiset.count_bind]
    change (∑ y ∈ U.toFinset, (Multiset.replicate (c y) y).count x) = c x
    rw [Finset.sum_eq_single x]
    · exact Multiset.count_replicate_self _ _
    · intro y _ hne
      simp only [Multiset.count_replicate, ite_eq_right hne]
    · intro hx
      have hu : x ∉ U := fun hu => hx (Multiset.mem_toFinset.mpr hu)
      have h0 := Multiset.count_eq_zero_of_notMem hu
      have hc : c x = 0 := by simp [c, h0]
      simp only [Multiset.count_replicate_self, hc]
  refine ⟨S, Multiset.ext' (fun x => ?_)⟩
  have hMap : (S.map τ).count x = S.count (τ x) := by
    have hm := Multiset.count_map_eq_count' τ S hτ.injective (τ x)
    rw [hτ x] at hm
    exact hm
  rw [Multiset.count_add, hMap, hS, hS]
  by_cases hx : τ x = x
  · obtain ⟨k,hk⟩ := hFixed x hx
    rw [hx]
    simp only [c, hx, ite_true, hk]
    omega
  · rcases lt_or_gt_of_ne hx with h | h
    · have hc₁ : c x = 0 := by simp [c, hx, not_lt_of_ge h.le]
      have hc₂ : c (τ x) = U.count x := by
        simp [c, hτ x, Ne.symm hx, h, hCount x]
      rw [hc₁, hc₂, zero_add]
    · have hc₁ : c x = U.count x := by simp [c, hx, h]
      have hc₂ : c (τ x) = 0 := by
        simp [c, hτ x, Ne.symm hx, not_lt_of_ge h.le]
      rw [hc₁, hc₂, add_zero]

end TuranConvex
