module

public import DoubleCritical.Extension
public import DoubleCritical.LabelPadding

/-! Exact request vocabulary in §4, using nonempty actual color classes
from the B-lane Served and ServedAfterDeletion definitions. Padding
preserves all three request conditions, even for new empty labels.
This does not assert the joined graph extension (Prop 4.1) yet. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

/-- Every allowed set is proper, every obstruction list member nonempty,
and obstruction, target and incidence witnesses as in §4. The index type
I records individual occurrences, allowing repeated blocks. -/
structure RequestConditions {V L I : Type*} (F : SimpleGraph V) (X : Set V)
    (B : I → Finset L) (Q : L → Set V) : Prop where
  proper : ∀ l, (Q l)ᶜ.Nonempty
  block_nonempty : ∀ i, (B i).Nonempty
  obstruction : ∀ C : F.Coloring (Fin (chi F)),
    ∃ i : I, ∀ l∈B i, ¬ Served C (Q l)
  target : ∃ C : (deleteVertices F X).Coloring (Fin (chi (deleteVertices F X))),
    ∃ D : Set L, Transversal B D ∧ ∀ l∈D, ServedAfterDeletion C (Q l)
  incidences : ∀ l z, z∉Q l →
    ∃ D : Set L, l∈D ∧ Transversal B D ∧
      ∃ C : (deleteVertices F {z}).Coloring (Fin (chi (deleteVertices F {z}))),
        ∀ k∈D, k≠l → ServedAfterDeletion C (Q k)

def padAllowed {V L : Type*} (Q : L → Set V) : PaddedLabel L → Set V
  | Sum.inl l => Q l
  | Sum.inr _ => ∅

theorem not_served_empty {V A : Type*} {F : SimpleGraph V}
    (C : F.Coloring A) : ¬ Served C (∅ : Set V) := by
  rintro ⟨v,hv⟩
  exact hv v rfl

theorem not_served_after_empty {V A : Type*} {F : SimpleGraph V} {X : Set V}
    (C : (deleteVertices F X).Coloring A) :
    ¬ ServedAfterDeletion C (∅ : Set V) := by
  rintro ⟨v,hv⟩
  exact hv v rfl

/-- Exactly 2*s0 new labels with empty allowed sets, shared across all
obstructions. Old incidences use their original transversal, while an
incidence at a new label uses the singleton containing that label. -/
theorem padding_preserves_requests {V L I : Type*} [Finite V] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I → Finset L} {Q : L → Set V}
    (hV : Nonempty V) (h : RequestConditions F X B Q) :
    RequestConditions F X (fun i => padBlock (B i)) (padAllowed Q) := by
  classical
  constructor
  · intro l
    cases l with
    | inl l => exact h.proper l
    | inr d =>
      obtain ⟨v⟩ := hV
      exact ⟨v,by simp [padAllowed]⟩
  · intro i
    obtain ⟨l,hl⟩ := h.block_nonempty i
    exact ⟨Sum.inl l,by simpa [padBlock] using hl⟩
  · intro C
    obtain ⟨i,hi⟩ := h.obstruction C
    refine ⟨i,?_⟩
    intro l hl
    cases l with
    | inl l => exact hi l (by simpa [padBlock] using hl)
    | inr d => exact not_served_empty C
  · obtain ⟨C,D,hD,hs⟩ := h.target
    refine ⟨C,liftLabels D,lift_transversal hD,?_⟩
    intro l hl
    cases l with
    | inl l => exact hs l hl
    | inr d => exact False.elim hl
  · intro l z hz
    cases l with
    | inl l =>
      obtain ⟨D,hl,hD,C,hs⟩ := h.incidences l z hz
      refine ⟨liftLabels D,hl,lift_transversal hD,C,?_⟩
      intro k hk hne
      cases k with
      | inl k => exact hs k hk (fun e => hne (congrArg Sum.inl e))
      | inr d => exact False.elim hk
    | inr d =>
      obtain ⟨C⟩ := colorable_chi (deleteVertices F {z})
      refine ⟨{Sum.inr d},by simp,dummy_singleton_transversal B d,C,?_⟩
      intro k hk hne
      exact False.elim (hne (by simpa using hk))

end DoubleCritical.ProductIsolation
