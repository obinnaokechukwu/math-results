module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Erdos1189

/-- Hall for two actual finite rosters; the matching returns a member of the target roster. -/
theorem finiteHall {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (rel : α → β → Prop) [DecidableRel rel]
    (h : ∀ A ⊆ S, A.card ≤ (T.filter fun b => ∃ a ∈ A, rel a b).card) :
    ∃ f : S → T, Function.Injective f ∧ ∀ a, rel a.val (f a).val := by
  classical
  let t : S → Finset β := fun a => T.filter (rel a.val)
  have hHall : ∀ A : Finset S, A.card ≤ (A.biUnion t).card := by
    intro A
    let B : Finset α := A.image Subtype.val
    have hB : B ⊆ S := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact x.property
    have hCard : B.card = A.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hEq : T.filter (fun b => ∃ a ∈ B, rel a b) = A.biUnion t := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_biUnion, t, B, Finset.mem_image]
      constructor
      · rintro ⟨hb,a,⟨x,hx,rfl⟩,hab⟩
        exact ⟨x,hx,hb,hab⟩
      · rintro ⟨x,hx,hb,hab⟩
        exact ⟨hb,x.val,⟨x,hx,rfl⟩,hab⟩
    rw [← hCard, ← hEq]
    exact h B hB
  obtain ⟨g,hg,hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let f : S → T := fun a => ⟨g a,(Finset.mem_filter.mp (hm a)).1⟩
  exact ⟨f,fun a b hab => hg (congrArg Subtype.val hab),fun a => (Finset.mem_filter.mp (hm a)).2⟩

end Erdos1189
