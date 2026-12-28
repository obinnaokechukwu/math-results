module

public import DoubleCritical.DeterministicLoss
public import DoubleCritical.OuterTargets
public import DoubleCritical.MarkedJoinPreservation
public import DoubleCritical.SpecialPhaseData
import Lean.Elab.Tactic.Omega

/-! §7 local target instantiation. For a loss-one edge the two endpoints
are the exact Lemma 5.2 target (loss one versus induced chromatic two).
For a marked subset, the prescribed induced graph and actual induced
graph have identical chromatic number, so the manuscript's strict
inequality supplies the same premise. All sets are actual finite sets,
not arbitrary target hypotheses. -/
@[expose] public section
namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P]
variable (D : PhaseData V P B K)

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem chi_induced_edge (x y : V) (ha : D.graph.Adj x y) :
    chi (D.graph.induce ({x,y} : Set V)) = 2 := by
  classical
  apply le_antisymm (chi_induce_pair_le D.graph x y)
  obtain ⟨C⟩ := colorable_chi (D.graph.induce ({x,y} : Set V))
  let a : ({x,y} : Set V) := ⟨x,by simp⟩
  let b : ({x,y} : Set V) := ⟨y,by simp⟩
  have hne : C a ≠ C b := C.valid ha
  have hv : (C a).val ≠ (C b).val := fun he => hne (Fin.ext he)
  have h1 := (C a).isLt
  have h2 := (C b).isLt
  omega

variable {p s q h : ℕ} (H : D.Conditions p s q h)

/-- The marked graph used by the paper is literally the prescribed graph
restricted to the marked vertex type. -/
def prescribedMarkedGraph : SimpleGraph D.marks :=
    D.markedGraph.induce (D.marks:Set V)

noncomputable def markedTargetFinset (X : Set D.marks) : Finset V := by
  classical
  exact X.toFinset.image Subtype.val

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
theorem markedTargetFinset_coe (X : Set D.marks) :
    (D.markedTargetFinset X : Set V) = Subtype.val '' X := by
  classical
  ext v
  simp [markedTargetFinset]

omit [Fintype P] [DecidableEq B] [Nonempty P] in
include H in
theorem markedTargetFinset_card (X : Set D.marks) :
    (D.markedTargetFinset X).card≤h := by
  classical
  have hu : X.toFinset.card ≤ Fintype.card D.marks := Finset.card_le_univ _
  have hi : (D.markedTargetFinset X).card≤X.toFinset.card := Finset.card_image_le
  have hm := H.markedCard
  rw [Fintype.card_coe] at hu
  omega

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty P] in
noncomputable def markedTargetIso (X : Set D.marks) :
    (D.prescribedMarkedGraph.induce X) ≃g
      D.graph.induce (D.markedTargetFinset X : Set V) := by
  let f : X → ↥(D.markedTargetFinset X : Set V) := fun x => ⟨x.val.val,by
    rw [D.markedTargetFinset_coe]
    exact ⟨x.val,x.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥(D.markedTargetFinset X : Set V) => z.val) hxy
    · intro y
      have hy : y.val ∈ Subtype.val '' X :=
        Eq.mp (congrArg (fun S : Set V => y.val ∈ S) (D.markedTargetFinset_coe X)) y.property
      obtain ⟨x,hx,hxy⟩ := hy
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  refine { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := ?_ }
  intro a b
  exact D.adj_marked_iff a.val.property b.val.property

noncomputable def markedRecognition (X : Set D.marks) : ℕ :=
    D.recognitionCount (D.markedTargetFinset X)

include H in
/-- The old factor carries the manuscript's actual marked profile:
prescribed induced graph and recognition loss, for every marked subset.
This is derived from the deterministic recognition theorem, not added
as a premise when §7 is assembled. -/
theorem phase_marked_profile (hs : s=9*p) :
    MarkedProfile D.prescribedMarkedGraph D.graph
      (⟨Subtype.val,Subtype.val_injective⟩ : D.marks ↪ V)
      D.markedRecognition := by
  refine ⟨?_,?_⟩
  · intro x y
    exact (D.adj_marked_iff x.property y.property).symm
  · intro X
    have hl := D.loss_exact H hs (D.markedTargetFinset X) (D.markedTargetFinset_card H X)
    rw [D.markedTargetFinset_coe] at hl
    exact hl

end DoubleCritical.PhaseData

namespace DoubleCritical.SpecialForms.SpecialSetCertificate

open DoubleCritical

universe u v
variable {B : Type u} [Fintype B] [DecidableEq B]
variable {N : Type v} [Fintype N] [DecidableEq N]
variable {d : ℕ} {b₀ : B} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))} {h : ℕ}
variable (A : SpecialSetCertificate b₀ M C h)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ X∈C,∀ x∈X,∀ y∈X,x≠y → G.Adj x y)
variable (Q : BinPacking A N)

/-- Mark subsets in the original distinguished block, before taking
their images in any outer join. -/
noncomputable def originalMarkSubset (X : Set M) : Finset (TernaryWord d) := by
  classical
  exact X.toFinset.image Subtype.val

theorem originalMarkSubset_le (X : Set M) : originalMarkSubset X ⊆ M := by
  classical
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

def originalMarkEmbedding : M ↪ Vertices B d :=
  (⟨Subtype.val,Subtype.val_injective⟩ : M ↪ TernaryWord d).trans (tag b₀)

/-- Equation (7) evaluated on literally the original marked graph and
hereditary face family, not just on a recognition-count parameter.
This is the old factor profile used by §7. -/
theorem original_marked_face_profile [Nonempty (Phases B d)]
    {s q : ℕ}
    (K : (A.toPhaseData G hclique Q).Conditions (3^(d-1)) s q h)
    (hs : s=9*3^(d-1))
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    MarkedProfile (G.induce (M : Set (TernaryWord d)))
      (A.toPhaseData G hclique Q).graph (originalMarkEmbedding (b₀:=b₀))
      (fun X => faceLoss C (originalMarkSubset X)) := by
  classical
  let D := A.toPhaseData G hclique Q
  have hm (x : M) : originalMarkEmbedding (b₀:=b₀) x ∈ D.marks :=
    Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩
  refine ⟨?_,?_⟩
  · intro x y
    exact (D.adj_marked_iff (hm x) (hm y)).symm
  · intro X
    let Y := originalMarkSubset X
    have hy : Y⊆M := originalMarkSubset_le X
    have hycard : (Y.map (tag b₀)).card≤h := by
      rw [Finset.card_map]
      have h1 := Finset.card_le_card hy
      have h2 := K.markedCard
      change A.globalMarks.card≤h at h2
      rw [A.global_marks_card] at h2
      exact h1.trans h2
    have he : (Y.map (tag b₀) : Set (Vertices B d)) = originalMarkEmbedding (b₀:=b₀) '' X := by
      ext z
      constructor
      · intro hz
        obtain ⟨y,hyz,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyz
        exact ⟨x,by simpa using hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact Finset.mem_map.mpr ⟨x.val,Finset.mem_image.mpr ⟨x,by simpa using hx,rfl⟩,rfl⟩
    have hl := D.loss_exact K hs (Y.map (tag b₀)) hycard
    rw [he] at hl
    exact hl.trans (A.toPhaseData_recognitionCount G hclique Q hhered Y hy)

end DoubleCritical.SpecialForms.SpecialSetCertificate
