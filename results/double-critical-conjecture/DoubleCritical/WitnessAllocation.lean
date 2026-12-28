module

public import DoubleCritical.BalancedOrientation
public import Mathlib.Data.Fin.Embedding

/-! # Disjoint outgoing witness assignments (§6.2)
The allocated slots have labels (phase, triple, repetition). An injective
choice of outgoing incidences assigns every slot a distinct other block.
An edge cannot be allocated at both endpoints because the orientation is
exclusive. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]

abbrev Slot (f q : ℕ) := Fin f × Fin 3 × Fin q

theorem slot_card (f q : ℕ) : Fintype.card (Slot f q) = f * 3 * q := by
  simp [Slot, Fintype.card_prod, Nat.mul_assoc]

noncomputable def allocate {A B : Type*} [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : A ↪ B :=
  (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin B).symm.toEmbedding)

noncomputable def pointAllocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) :
    Slot f q ↪ {l : Line E // PointSends (halfLabel half hc) p l} :=
  allocate (by rw [slot_card, point_outdegree_half half hc]; exact h)

noncomputable def lineAllocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (l : Line E) :
    Slot f q ↪ {p : Point E // LineSends (halfLabel half hc) l p} :=
  allocate (by rw [slot_card, line_outdegree_half half hc]; exact h)

/-- Distinct slots of the same root have distinct witness blocks; identity
of the underlying line already implies equality as a subtype. -/
theorem pointAllocation_injective_block (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) :
    Function.Injective (fun s : Slot f q => (pointAllocation half f q hc h p s).val) :=
  fun _ _ he => (pointAllocation half f q hc h p).injective (Subtype.ext he)

theorem lineAllocation_injective_block (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (l : Line E) :
    Function.Injective (fun s : Slot f q => (lineAllocation half f q hc h l s).val) :=
  fun _ _ he => (lineAllocation half f q hc h l).injective (Subtype.ext he)

/-- Opposite endpoints cannot both allocate the same incidence edge. -/
theorem no_double_allocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) (l : Line E) (s t : Slot f q) :
    ¬ ((pointAllocation half f q hc h p s).val = l ∧
       (lineAllocation half f q hc h l t).val = p) := by
  rintro ⟨hp, hl⟩
  have hs := (pointAllocation half f q hc h p s).property.2
  have ht := (lineAllocation half f q hc h l t).property.2
  rw [hp] at hs
  rw [hl] at ht
  exact ht hs

end DoubleCritical.IncidencePlane
