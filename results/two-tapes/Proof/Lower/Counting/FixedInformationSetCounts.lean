module

public import FiniteCountAlgebra

import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Exact finite conditioning on the original independent outside information. -/

namespace TwoTapes.WindowList

open scoped BigOperators

private theorem count_event_mono {X : Type*} [Fintype X] {P Q : X → Prop}
    (h : ∀ x, P x → Q x) : countWhere P ≤ countWhere Q := by
  classical
  rw [countWhere_eq_card P _, countWhere_eq_card Q _]
  let f (x : {x // P x}) : {x // Q x} := ⟨x.val, h x.val x.property⟩
  apply Fintype.card_le_of_injective f
  intro x y he
  exact Subtype.ext (congrArg (fun z : {x // Q x} => z.val) he)

/-- Fixing an outside coordinate in a Cartesian uniform sample space
leaves exactly one copy of the original full inside event, independent
of whether any of its points meet later resource tests. -/
theorem fixed_outside_slice_count {O Z : Type*} [Fintype O] [Fintype Z]
    (outside : O) (event : O → Z → Prop) :
    countWhere (fun a : O × Z => a.1 = outside ∧ event a.1 a.2) =
      countWhere (event outside) := by
  classical
  let E : {a : O × Z // a.1 = outside ∧ event a.1 a.2} ≃ {z : Z // event outside z} :=
    { toFun := fun a => ⟨a.val.2, by simpa only [a.property.1] using a.property.2⟩
      invFun := fun z => ⟨(outside, z.val), rfl, z.property⟩
      left_inv := by
        rintro ⟨⟨o, z⟩, ho, hz⟩
        change o = outside at ho
        subst o
        rfl
      right_inv := fun _ => rfl }
  rw [countWhere_eq_card _ _, countWhere_eq_card _ _]
  exact Fintype.card_congr E

/-- A preimage of an inside-label projection is counted with all finer
labels, not just the finer choices on which a candidate guess succeeds. -/
theorem full_projection_product_count {Z F : Type*} [Fintype Z] [Fintype F] (P : Z → Prop) :
    countWhere (fun w : Z × F => P w.1) = countWhere P * Fintype.card F := by
  classical
  let e : {w : Z × F // P w.1} ≃ ({z : Z // P z} × F) :=
    { toFun := fun w => (⟨w.val.1, w.property⟩, w.val.2)
      invFun := fun w => ⟨(w.1.val, w.2), w.1.property⟩
      left_inv := by rintro ⟨⟨z, f⟩, h⟩; rfl
      right_inv := by rintro ⟨⟨z, h⟩, f⟩; rfl }
  rw [countWhere_eq_card _ _, countWhere_eq_card P _, ← Fintype.card_prod]
  exact Fintype.card_congr e

theorem event_count_product_fubini {O Z : Type*} [Fintype O] [Fintype Z]
    (event : O → Z → Prop) :
    countWhere (fun a : O × Z => event a.1 a.2) = ∑ o : O, countWhere (event o) := by
  classical
  let e : {a : O × Z // event a.1 a.2} ≃ (Σ o : O, {z : Z // event o z}) :=
    { toFun := fun a => ⟨a.val.1, ⟨a.val.2, a.property⟩⟩
      invFun := fun w => ⟨(w.1, w.2.val), w.2.property⟩
      left_inv := by rintro ⟨⟨o, z⟩, h⟩; rfl
      right_inv := by rintro ⟨o, ⟨z, h⟩⟩; rfl }
  calc
    _ = Fintype.card {a : O × Z // event a.1 a.2} := countWhere_eq_card _ _
    _ = Fintype.card (Σ o : O, {z : Z // event o z}) := Fintype.card_congr e
    _ = _ := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun o _ => (countWhere_eq_card _ _).symm

/-- Average fixed-parent label counts over original outside information.
Exceptional data are charged by their true outside cardinal; all finer
labels retain the full factor. When the three factors are nonempty, the
unconditioned denominator is card O * card Z * card F, so the bound is
the sum of the exceptional outside fraction and bound/card Z. -/
theorem fixed_information_set_average {O Z F : Type*} [Fintype O] [Fintype Z] [Fintype F]
    (bad : O → Prop) (hit : O → Z → F → Prop) (bound : Nat)
    (hGood : ∀ o, ¬ bad o → countWhere (fun z : Z => ∃ f : F, hit o z f) ≤ bound) :
    countWhere (fun a : (O × Z) × F => hit a.1.1 a.1.2 a.2) ≤
      (countWhere bad * Fintype.card Z + Fintype.card O * bound) * Fintype.card F := by
  classical
  let P (o : O) (z : Z) := ∃ f : F, hit o z f
  have hRow (o : O) : countWhere (P o) ≤ (if bad o then Fintype.card Z else 0) + bound := by
    by_cases hBad : bad o
    · have hTotal : countWhere (P o) ≤ Fintype.card Z := by
        rw [← countWhere_true (X := Z)]
        exact count_event_mono (fun _ _ => True.intro)
      exact Nat.le_trans hTotal (by simp [hBad])
    · simpa only [ite_eq_right hBad, Nat.zero_add] using hGood o hBad
  have hBadSum :
      (∑ o : O, if bad o then Fintype.card Z else 0) = countWhere bad * Fintype.card Z := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, Nat.nsmul_eq_mul]
    rw [countWhere_eq_card bad _, Fintype.card_subtype]
  have hProjected : countWhere (fun a : O × Z => P a.1 a.2) ≤
      countWhere bad * Fintype.card Z + Fintype.card O * bound := by
    rw [event_count_product_fubini]
    calc
      _ ≤ ∑ o : O, ((if bad o then Fintype.card Z else 0) + bound) :=
        Finset.sum_le_sum fun o _ => hRow o
      _ = _ := by
        rw [Finset.sum_add_distrib, hBadSum]
        simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  calc
    _ ≤ countWhere (fun a : (O × Z) × F => P a.1.1 a.1.2) :=
      count_event_mono (fun a h => ⟨a.2, h⟩)
    _ = countWhere (fun a : O × Z => P a.1 a.2) * Fintype.card F :=
      full_projection_product_count (fun a : O × Z => P a.1 a.2)
    _ ≤ _ := Nat.mul_le_mul_right _ hProjected

end TwoTapes.WindowList
