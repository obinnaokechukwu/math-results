module
public import SharpSparseBases.AlgorithmPivot
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Exact top-s row selection by a finite, stable score sort. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

def rowOrder {R : ℕ} (score : Fin R→ℕ) (p : Fin R) : List (Fin R) :=
  ((List.ofFn fun x : Fin R=>x).filter (·≠p)).mergeSort fun x y=>decide (score y≤score x)

def topRows {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ) : Finset (Fin R) :=
  ((rowOrder score p).take s).toFinset

theorem rowOrder_nodup {R : ℕ} (score : Fin R→ℕ) (p : Fin R) :
    (rowOrder score p).Nodup := by
  unfold rowOrder
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact (List.nodup_ofFn.mpr fun _ _ h=>h).filter _

theorem rowOrder_mem {R : ℕ} (score : Fin R→ℕ) (p x : Fin R) :
    x∈rowOrder score p ↔ x≠p := by simp [rowOrder,List.mem_ofFn]

theorem rowOrder_length {R : ℕ} (score : Fin R→ℕ) (p : Fin R) :
    (rowOrder score p).length=R-1 := by
  rw [←List.toFinset_card_of_nodup (rowOrder_nodup score p)]
  have h : (rowOrder score p).toFinset=Finset.univ.erase p := by ext x; simp [rowOrder_mem]
  rw [h,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem topRows_card {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ) (hs:s≤R-1) :
    (topRows score p s).card=s := by
  unfold topRows
  rw [List.toFinset_card_of_nodup ((rowOrder_nodup score p).take),List.length_take,rowOrder_length,min_eq_left hs]

theorem topRows_ne {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ) (x : Fin R)
    (hx : x∈topRows score p s) : x≠p := by
  apply (rowOrder_mem score p x).mp
  exact List.mem_of_mem_take (List.mem_toFinset.mp hx)

theorem topRows_dominates {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ) (x y : Fin R)
    (hx:x∈topRows score p s) (hy:y∉topRows score p s) (hyp:y≠p) : score y≤score x := by
  have hsort : (rowOrder score p).Pairwise (fun x y=>decide (score y≤score x)) := by
    unfold rowOrder
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · intro a b
      rcases le_total (score a) (score b) with h|h <;> simp [h]
  have hx' : x∈(rowOrder score p).take s := List.mem_toFinset.mp hx
  have hy' : y∈(rowOrder score p).drop s := by
    have hh := (rowOrder_mem score p y).mpr hyp
    rw [←List.take_append_drop s (rowOrder score p),List.mem_append] at hh
    exact hh.resolve_left (fun h=>hy (List.mem_toFinset.mpr h))
  rw [←List.take_append_drop s (rowOrder score p),List.pairwise_append] at hsort
  exact of_decide_eq_true (hsort.2.2 x hx' y hy')

/-- The literal top-s rows have at least the same pointwise lower bound
as any size-s collection of eligible rows. -/
theorem topRows_lower {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ)
    (hs:s≤R-1) (S : Finset (Fin R)) (hS:S.card=s)
    (hne:∀ x∈S,x≠p) (q:ℕ) (hq:∀ x∈S,q≤score x) :
    ∀ x∈topRows score p s,q≤score x := by
  intro x hx
  by_cases h:x∈S
  · exact hq x h
  · have hn : ¬ S⊆topRows score p s := by
      intro hsub
      have he := Finset.eq_of_subset_of_card_le hsub (by rw [hS,topRows_card _ _ _ hs])
      exact h (he ▸ hx)
    obtain ⟨y,hy,hy'⟩:=Finset.not_subset.mp hn
    exact (hq y hy).trans (topRows_dominates score p s x y hx hy' (hne y hy))

end SharpSparseBases.Algorithm
