module

public import WindowListCombinatorialStatement

import BoundedAdviceCard
import FiniteCountAlgebra
import FixedDescriptionAdvice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Combine the per-guess tail input with the actual nested finite unions. -/

namespace TwoTapes.WindowList

open scoped BigOperators

/-- The number of valid ordered lists, counting only pairwise disjoint full windows. -/
noncomputable def disjointStartCount (N l s : Nat) : Nat :=
  countWhere (fun a : Fin s → WindowStart N l => DisjointWindows a)

/-- Forget disjointness and window extent to bound the number of ordered lists.
This bound is valid also for an empty list or no available starts. -/
theorem disjoint_start_count_le_pow (N l s : Nat) :
    disjointStartCount N l s ≤ N ^ s := by
  classical
  let A := {a : Fin s → WindowStart N l // DisjointWindows a}
  let f : A → (Fin s → Fin N) := fun a j => (a.val j).val
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext j
    exact Subtype.ext (congrFun h j)
  unfold disjointStartCount
  calc
    _ = Fintype.card A := countWhere_eq_card _ _
    _ ≤ Fintype.card (Fin s → Fin N) := Fintype.card_le_of_injective f hf
    _ = _ := by simp only [Fintype.card_fun, Fintype.card_fin]

/-- Make the match bank, description union, and choices of word explicit.
The sole local estimate supplied is a uniform *count* bound for a single guess
at the scale. Advice can choose its own offsets, and the bad event still
chooses its description and starts after seeing the data. This statement
retains the actual disjoint-list count and both free-bit factors. -/
theorem finite_bad_event_card_from_guess_count {κ N : Nat} {scales : Finset Nat}
    (c : Cutoffs scales) (decode : FiniteDecoder κ c) (q : ↥scales → Nat)
    (hTail : ∀ (m : ↥scales) (g : Guess (m.val / 16) (m.val / 64)),
      countWhere (fun w => g.disagreements w ≤ c.errors m) ≤ q m) :
    countWhere (finiteBadData (N := N) decode) ≤
      ∑ m : ↥scales, κ * ((2 ^ (c.desc m + 1) - 1) *
        (disjointStartCount N (m.val / 16) c.listLength *
          ((2 ^ (c.advice m + 1) - 1) * q m) ^ c.listLength *
          2 ^ (N - c.listLength * (m.val / 16)) * 2 ^ ((κ - 1) * N))) := by
  classical
  let starts (m : ↥scales) := disjointStartCount N (m.val / 16) c.listLength
  let advice (m : ↥scales) : Nat := (2 ^ (c.advice m + 1) - 1) * q m
  let free (m : ↥scales) : Nat := 2 ^ (N - c.listLength * (m.val / 16))
  let other : Nat := 2 ^ ((κ - 1) * N)
  let term (m : ↥scales) := starts m * (advice m) ^ c.listLength * free m * other
  have hbank (m : ↥scales) (i : Fin κ) (W : BoundedWord (c.desc m)) :
      countWhere (acceptsWindow decode m i W) ≤ advice m := by
    exact count_advice_union_le (decode m i W)
      (fun g w => g.disagreements w ≤ c.errors m) (q m) (hTail m)
  have hdesc (m : ↥scales) :
      Fintype.card (BoundedWord (c.desc m)) = 2 ^ (c.desc m + 1) - 1 := by
    rw [← boundedWord_card_add_one (c.desc m), Nat.add_sub_cancel]
  calc
    _ ≤ ∑ m : ↥scales, ∑ i : Fin κ, ∑ W : BoundedWord (c.desc m),
        starts m * (countWhere (acceptsWindow decode m i W)) ^ c.listLength *
          free m * other :=
      finite_bad_event_union_card c decode
    _ ≤ ∑ m : ↥scales, ∑ _i : Fin κ, ∑ _W : BoundedWord (c.desc m), term m := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro W _
      exact Nat.mul_le_mul_right other <| Nat.mul_le_mul_right (free m) <|
        Nat.mul_le_mul_left (starts m) (Nat.pow_le_pow_left (hbank m i W) c.listLength)
    _ = ∑ m : ↥scales, κ * ((2 ^ (c.desc m + 1) - 1) * term m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Fintype.card_fin, hdesc]

/-- The same pre-normalized bound with the manuscript's ordered-starts upper
count. The exact-support theorem above remains available; this corollary
does not claim a positive number of valid lists when none fit. -/
theorem finite_bad_event_card_from_guess_count_ordered {κ N : Nat} {scales : Finset Nat}
    (c : Cutoffs scales) (decode : FiniteDecoder κ c) (q : ↥scales → Nat)
    (hTail : ∀ (m : ↥scales) (g : Guess (m.val / 16) (m.val / 64)),
      countWhere (fun w => g.disagreements w ≤ c.errors m) ≤ q m) :
    countWhere (finiteBadData (N := N) decode) ≤
      ∑ m : ↥scales, κ * ((2 ^ (c.desc m + 1) - 1) *
        (N ^ c.listLength *
          ((2 ^ (c.advice m + 1) - 1) * q m) ^ c.listLength *
          2 ^ (N - c.listLength * (m.val / 16)) * 2 ^ ((κ - 1) * N))) := by
  refine Nat.le_trans (finite_bad_event_card_from_guess_count (N := N) c decode q hTail) ?_
  apply Finset.sum_le_sum
  intro m _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact disjoint_start_count_le_pow N (m.val / 16) c.listLength

end TwoTapes.WindowList
