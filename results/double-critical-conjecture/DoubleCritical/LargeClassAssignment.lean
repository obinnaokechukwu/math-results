module

public import DoubleCritical.RecognitionConditions
public import DoubleCritical.ClassArithmetic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # From a coloring to its recognized bins (§6.1).
A color is represented by its original (undeleted) vertex set. Large
classes are assigned to a unique phase/bin name; the unassigned small
classes, marks and deletions bound the uncovered vertices. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def classVertices (c : Fin k) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ hx : x ∉ X, C ⟨x,hx⟩ = c)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem mem_classVertices_iff (c : Fin k) (x : V) :
    x ∈ D.classVertices C c ↔ ∃ hx : x ∉ X, C ⟨x,hx⟩ = c := by
  classical
  simp [classVertices]

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem classVertices_stable (c : Fin k) :
    D.Stable (D.classVertices C c) := by
  intro x hx y hy hadj
  obtain ⟨h1,e1⟩ := (D.mem_classVertices_iff C c x).mp hx
  obtain ⟨h2,e2⟩ := (D.mem_classVertices_iff C c y).mp hy
  exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj ⟨x,h1⟩ ⟨y,h2⟩ from hadj) (e1.trans e2.symm)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem survivor_in_class (x : ((X : Set V)ᶜ : Set V)) :
    x.val ∈ D.classVertices C (C x) :=
  (D.mem_classVertices_iff C (C x) x.val).mpr ⟨x.property,rfl⟩

abbrev LargeColors (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k)) :=
  {c : Fin k // D.large (D.classVertices C c)}

noncomputable def assignBin (H : D.Conditions p s q h) (c : D.LargeColors C) : P × B :=
  Classical.choose (ExistsUnique.exists (H.recognize _ (D.classVertices_stable C c.val) c.property))

omit [Fintype P] [DecidableEq B] in
theorem class_subset_assigned (H : D.Conditions p s q h) (c : D.LargeColors C) :
    D.classVertices C c.val ⊆ D.bin (D.assignBin C H c).1 (D.assignBin C H c).2 :=
  Classical.choose_spec (ExistsUnique.exists (H.recognize _ (D.classVertices_stable C c.val) c.property))

noncomputable def assignedBins (H : D.Conditions p s q h) : Finset (P × B) := by
  classical
  exact Finset.univ.image (D.assignBin C H)

omit [Fintype P] in
theorem assignedBins_card_le (H : D.Conditions p s q h) :
    (D.assignedBins C H).card ≤ k := by
  classical
  unfold assignedBins
  exact Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le (fun c : Fin k => D.large (D.classVertices C c))).trans (by simp))

noncomputable def smallColors : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun c => ¬D.large (D.classVertices C c))

noncomputable def smallUnmarkedUnion : Finset V := by
  classical
  exact (D.smallColors C).biUnion (fun c => D.classVertices C c \ D.marks)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem smallUnmarkedUnion_card_le : (D.smallUnmarkedUnion C).card ≤ 199*k := by
  classical
  have hu : (D.smallColors C).card ≤ k := by
    simpa using (D.smallColors C).card_le_univ
  have ha : (D.smallUnmarkedUnion C).card ≤ (D.smallColors C).card*199 :=
    Finset.card_biUnion_le_card_mul _ _ _ (by
      intro c hc
      have hsmall : ¬D.large (D.classVertices C c) := (Finset.mem_filter.mp hc).2
      unfold large at hsmall
      omega)
  omega

omit [Fintype P] in
/-- Every vertex outside the assigned bins lies either in an unmarked
small class, among the marks, or in the deleted set. -/
theorem uncovered_subset (H : D.Conditions p s q h) :
    (Finset.univ \ D.unionBins (D.assignedBins C H)) ⊆
      D.smallUnmarkedUnion C ∪ D.marks ∪ X := by
  classical
  intro x hx
  by_cases hX : x ∈ X
  · exact Finset.mem_union_right _ hX
  · by_cases hm : x ∈ D.marks
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    · let v : ((X : Set V)ᶜ : Set V) := ⟨x,hX⟩
      let c := C v
      have hc : x ∈ D.classVertices C c := D.survivor_in_class C v
      have hsmall : ¬D.large (D.classVertices C c) := by
        intro hl
        let a : D.LargeColors C := ⟨c,hl⟩
        have hbin : x ∈ D.bin (D.assignBin C H a).1 (D.assignBin C H a).2 :=
          D.class_subset_assigned C H a hc
        have hmemb : D.assignBin C H a ∈ D.assignedBins C H := by
          exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
        have hcovered : x ∈ D.unionBins (D.assignedBins C H) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.assignBin C H a,hmemb,hbin⟩⟩
        exact (Finset.mem_sdiff.mp hx).2 hcovered
      have hs : c ∈ D.smallColors C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsmall⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨c,hs,Finset.mem_sdiff.mpr ⟨hc,hm⟩⟩))

omit [Fintype P] in
theorem uncovered_card_le (H : D.Conditions p s q h) (hk : k ≤ 10*p) (hX : X.card ≤ h) :
    (Finset.univ \ D.unionBins (D.assignedBins C H)).card ≤ 2000*p := by
  have hu := Finset.card_le_card (D.uncovered_subset C H)
  have h₁ := Finset.card_union_le (D.smallUnmarkedUnion C) D.marks
  have h₂ := Finset.card_union_le (D.smallUnmarkedUnion C ∪ D.marks) X
  have h₃ := ClassArithmetic.uncovered_le p h k (D.smallUnmarkedUnion C).card D.marks.card X.card
    hk (D.smallUnmarkedUnion_card_le C) H.markedCard hX H.largeParameters.1
  omega

omit [Fintype P] in
/-- A phase with the manuscript's strict coverage threshold exists for
every coloring in the allowed color count. -/
theorem represented_phase (H : D.Conditions p s q h) (hk : k ≤ 10*p) (hX : X.card ≤ h) :
    ∃ π : P, 4*((D.assignedBins C H).filter (fun i => i.1 = π)).card+p > 4*s :=
  H.coverage _ ((D.assignedBins_card_le C H).trans hk) (D.uncovered_card_le C H hk hX)

end DoubleCritical.PhaseData
