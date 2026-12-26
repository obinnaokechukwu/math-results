module

public import FiniteCountAlgebra

import BoundedAdviceCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Exact advice-string counting and the finite union for one fixed description. -/

namespace TwoTapes.WindowList

open scoped BigOperators

private theorem countWhere_false {X : Type*} [Fintype X] :
    countWhere (fun _ : X => False) = 0 := by
  classical
  let _ : IsEmpty {x : X // False} := ⟨fun x => x.property⟩
  exact (countWhere_eq_card _ _).trans Fintype.card_eq_zero

/-- With the description fixed, use one per-guess bound for the union
over all allowable advice. The decoder may choose arbitrary distinct offsets
for each advice; `none` contributes no event. -/
theorem count_advice_union_le {budget l v : Nat}
    (decode : BoundedWord budget → Option (Guess l v))
    (M : Guess l v → Bits l → Prop) (q : Nat)
    (hq : ∀ g, countWhere (M g) ≤ q) :
    countWhere (fun w => ∃ (z : BoundedWord budget) (g : Guess l v),
      decode z = some g ∧ M g w) ≤
      (2 ^ (budget + 1) - 1) * q := by
  classical
  let P (z : BoundedWord budget) (w : Bits l) :=
    ∃ g : Guess l v, decode z = some g ∧ M g w
  have hP (z : BoundedWord budget) : countWhere (P z) ≤ q := by
    cases hz : decode z with
    | none =>
      have hfalse (w : Bits l) : P z w ↔ False := by
        constructor
        · rintro ⟨g,hg,_⟩
          rw [hz] at hg
          contradiction
        · exact False.elim
      rw [countWhere_congr hfalse, countWhere_false]
      exact Nat.zero_le _
    | some g =>
      have hmatch (w : Bits l) : P z w ↔ M g w := by
        constructor
        · rintro ⟨g',hg',hw⟩
          rw [hz] at hg'
          have heq := Option.some.inj hg'
          simpa only [← heq] using hw
        · intro hw
          exact ⟨g,hz,hw⟩
      rw [countWhere_congr hmatch]
      exact hq g
  have hcard : Fintype.card (BoundedWord budget) = 2 ^ (budget + 1) - 1 := by
    have h := boundedWord_card_add_one budget
    omega
  calc
    _ ≤ ∑ z : BoundedWord budget, countWhere (P z) := countWhere_exists_le P
    _ ≤ ∑ _z : BoundedWord budget, q := Finset.sum_le_sum fun z _ => hP z
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, hcard]

end TwoTapes.WindowList
