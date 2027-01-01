module

public import DoubleCriticalV2.Cube.FreeCellReservation
public import DoubleCritical.RequestConditions

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube
open DoubleCritical.ProductIsolation

/-- The optional prescription is allowed by a box, if any of its fixed
values at the prescribed coordinate equals the prescribed value. -/
def AllowsPrescription {n : ℕ} (C : Cell n) (p : Option (Fin n × Bool)) : Prop :=
  match p with
  | none => True
  | some ib => ∀ b, C ib.1 = some b → ib.2 = b

def MeetsPrescription {n : ℕ} (x : Word n) (p : Option (Fin n × Bool)) : Prop :=
  match p with
  | none => True
  | some ib => x ib.1 = ib.2

def activeLabels {n : ℕ} {A L : Type*} (cells : A → Cell n)
    (label : A → L) (x : Word n) : Set L :=
  {l | ∃ a, label a = l ∧ Matches (cells a) x}

/-- Exact §2.2 interface; A indexes individual occurrences, not labels or
the set of distinct geometrical boxes. This structure is a target for the
new §3 proof, not an assumption that the required selector exists. -/
structure OccurrenceSelector {I L A : Type*} {n : ℕ} (B : I → Finset L)
    (cells : A → Cell n) (label : A → L) : Prop where
  active_transversal : ∀ x, Transversal B (activeLabels cells label x)
  target_word : ∀ D : Set L, Transversal B D →
    ∃ x, activeLabels cells label x ⊆ D
  isolated_word : ∀ (D : Set L) (a : A) (p : Option (Fin n × Bool)),
    Transversal B D → label a ∈ D → AllowsPrescription (cells a) p →
    ∃ x, Matches (cells a) x ∧ MeetsPrescription x p ∧
      activeLabels cells label x ⊆ D ∧
      ∀ a', Matches (cells a') x → label a' = label a → a' = a

/-- The injection embeds box coordinates into the free coordinates of
one reserved cell. Outside the injection, retain the parent prescription. -/
noncomputable def liftCell {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m) : Cell n := by
  classical
  exact fun j => if h : ∃ i, e i = j then box (Classical.choose h) else parent j

theorem liftCell_on {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m) (i : Fin m) :
    liftCell parent e box (e i) = box i := by
  classical
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  unfold liftCell
  rw [dite_eq_left h]
  exact congrArg box (e.injective (Classical.choose_spec h))

theorem liftCell_off {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m) (j : Fin n)
    (h : ¬ ∃ i, e i = j) :
    liftCell parent e box j = parent j := by
  classical
  unfold liftCell
  exact dite_eq_right h

theorem matches_liftCell_iff {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m) (x : Word n)
    (hfree : ∀ i, parent (e i) = none) :
    Matches (liftCell parent e box) x ↔
      Matches parent x ∧ Matches box (fun i => x (e i)) := by
  classical
  constructor
  · intro hx
    constructor
    · intro j b hb
      have hj : ¬ ∃ i, e i = j := by
        rintro ⟨i,rfl⟩
        rw [hfree i] at hb
        cases hb
      exact hx j b ((liftCell_off parent e box j hj).trans hb)
    · intro i b hb
      exact hx (e i) b ((liftCell_on parent e box i).trans hb)
  · rintro ⟨hp,hl⟩ j b hb
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      exact hl i b ((liftCell_on parent e box i).symm.trans hb)
    · exact hp j b ((liftCell_off parent e box j hj).symm.trans hb)

theorem liftCell_parent_fixed {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m)
    (hfree : ∀ i, parent (e i) = none) (j : Fin n) (b : Bool)
    (hb : parent j = some b) :
    liftCell parent e box j = some b := by
  have hj : ¬ ∃ i, e i = j := by
    rintro ⟨i,rfl⟩
    rw [hfree i] at hb
    cases hb
  exact (liftCell_off parent e box j hj).trans hb

theorem liftCell_unused_free {m n : ℕ} (parent : Cell n)
    (e : Fin m ↪ Fin n) (box : Cell m) (j : Fin n)
    (hfree : parent j = none) (hoff : ¬ ∃ i, e i = j) :
    liftCell parent e box j = none :=
  (liftCell_off parent e box j hoff).trans hfree

theorem liftCell_other_parent_disjoint {m k n : ℕ} (parent other : Cell n)
    (e : Fin m ↪ Fin n) (f : Fin k ↪ Fin n)
    (box : Cell m) (remote : Cell k)
    (he : ∀ i, parent (e i) = none) (hf : ∀ i, other (f i) = none)
    (h : Disjoint parent other) :
    Disjoint (liftCell parent e box) (liftCell other f remote) := by
  rintro ⟨x,hx,hy⟩
  exact h ⟨x,((matches_liftCell_iff parent e box x he).mp hx).1,
    ((matches_liftCell_iff other f remote x hf).mp hy).1⟩

end DoubleCritical.V2
