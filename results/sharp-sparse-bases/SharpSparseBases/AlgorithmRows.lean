module
public import SharpSparseBases.AlgorithmWeightedJ
import all SharpSparseBases.WitnessGreedy
import Mathlib.Tactic

/-! # Single-pass deterministic greedy coverage
A skipped row cannot become eligible after coverage grows. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

def greedyRowScan {X A : Type} [DecidableEq X] [DecidableEq A]
    (cover : X→Finset A) (t : ℚ) : List X → Finset X → Finset X
  | [], s => s
  | x::xs,s =>
      if t ≤ ((cover x \ coveredRows cover s).card : ℚ)
      then greedyRowScan cover t xs (insert x s)
      else greedyRowScan cover t xs s

theorem coveredRows_mono {X A : Type} [DecidableEq A] (cover : X→Finset A)
    {s u : Finset X} (h : s⊆u) : coveredRows cover s⊆coveredRows cover u := by
  intro a ha
  obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨x,h hx,hm⟩

theorem greedyRowScan_mono {X A : Type} [DecidableEq X] [DecidableEq A]
    (cover : X→Finset A) (t : ℚ) (xs : List X) (s : Finset X) :
    s⊆greedyRowScan cover t xs s := by
  induction xs generalizing s with
  | nil => exact Finset.Subset.rfl
  | cons x xs ih =>
    unfold greedyRowScan
    split
    · exact (Finset.subset_insert _ _).trans (ih _)
    · exact ih _

theorem greedyRowScan_cost {X A : Type} [DecidableEq X] [DecidableEq A]
    (cover : X→Finset A) (t : ℚ) (xs : List X) (s : Finset X)
    (h : (s.card:ℚ)*t≤(coveredRows cover s).card) :
    ((greedyRowScan cover t xs s).card:ℚ)*t≤(coveredRows cover (greedyRowScan cover t xs s)).card := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    unfold greedyRowScan
    split
    · rename_i hgain
      apply ih
      by_cases hx : x∈s
      · simpa [Finset.insert_eq_of_mem hx] using h
      · rw [Finset.card_insert_of_notMem hx]
        have hc : coveredRows cover (insert x s) = cover x ∪ coveredRows cover s := by
          simp [coveredRows,Finset.biUnion_insert]
        have hcard : (coveredRows cover (insert x s)).card =
            (cover x \ coveredRows cover s).card + (coveredRows cover s).card := by
          rw [hc]
          have h₁ := Finset.card_union_add_card_inter (cover x) (coveredRows cover s)
          have h₂ := Finset.card_sdiff_add_card_inter (cover x) (coveredRows cover s)
          omega
        rw [hcard]
        push_cast
        nlinarith
    · exact ih _ h

theorem greedyRowScan_stop {X A : Type} [DecidableEq X] [DecidableEq A]
    (cover : X→Finset A) (t : ℚ) (ht : 0<t) (xs : List X) (s : Finset X) :
    ∀ x∈xs,((cover x \ coveredRows cover (greedyRowScan cover t xs s)).card:ℚ)<t := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold greedyRowScan
      split
      · have hy : x∈greedyRowScan cover t ys (insert x s) :=
          (greedyRowScan_mono cover t ys (insert x s)) (by simp)
        have hsub : cover x⊆coveredRows cover (greedyRowScan cover t ys (insert x s)) :=
          fun a ha=>Finset.mem_biUnion.mpr ⟨x,hy,ha⟩
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
        simpa using ht
      · rename_i h
        have hs := coveredRows_mono cover (greedyRowScan_mono cover t ys s)
        have hle : ((cover x \ coveredRows cover (greedyRowScan cover t ys s)).card:ℚ) ≤
            (cover x \ coveredRows cover s).card := by
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff (by rfl) hs)
        exact hle.trans_lt (lt_of_not_ge h)
    · unfold greedyRowScan
      split <;> exact ih _ x hx

def selectRows {R C : ℕ} (cover : Fin R → Finset (Fin C)) (t : ℚ) : Finset (Fin R) :=
  greedyRowScan cover t (List.ofFn id) ∅

theorem selectRows_correct {R C : ℕ} (cover : Fin R → Finset (Fin C)) (t : ℚ) (ht : 0<t) :
    ((selectRows cover t).card:ℚ)*t ≤ (coveredRows cover (selectRows cover t)).card ∧
    ∀ x,((cover x \ coveredRows cover (selectRows cover t)).card:ℚ)<t := by
  refine ⟨greedyRowScan_cost cover t _ _ (by simp),?_⟩
  intro x
  exact greedyRowScan_stop cover t ht _ _ x (List.mem_ofFn.mpr ⟨x,rfl⟩)

end SharpSparseBases.Algorithm
