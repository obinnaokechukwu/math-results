module

public import DoubleCritical.PhaseSampleSpace
public import DoubleCritical.Lemma51MarkEmbedding
public import DoubleCritical.DeterministicLoss
public import DoubleCritical.TypeWitnesses

/-! Transport the chosen original marked graph and every marked deletion
through the actual sample's distinguished block. No optimum-palette or
probabilistic assumption is needed for these deterministic identities. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u v
variable {α : Type u} [Fintype α] [DecidableEq α]
variable {E : Type v} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ} {b₀ : Block E m}
variable (K : Finset (Finset α)) (G₀ : SimpleGraph α)
variable (i : α ↪ TernaryWord d)
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ ((Finset.univ : Finset α).map i)
  (K.map (markFaceEmbedding i)) h) (hd : 1≤d)
variable (hclique : ∀ S∈K.map (markFaceEmbedding i),∀ x∈S,∀ y∈S,x≠y → (G₀.map i).Adj x y)
variable (ω : PhaseSamples A)

omit [DecidableEq α] in
/-- The distinguished block embedding has exactly all original marks
as its image in the selected graph. -/
theorem lemma51_sample_marked_image :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) := by
  change ((Finset.univ : Finset α).map i).map (tag b₀) = _
  exact Finset.map_map i (tag b₀) _

omit [DecidableEq α] in
/-- The actual sample graph preserves both edges and nonedges on the
entire original marked graph. -/
theorem lemma51_sample_marked_adjacency (x y : α) :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).graph.Adj ((i.trans (tag b₀)) x) ((i.trans (tag b₀)) y) ↔ G₀.Adj x y := by
  have hx : (i.trans (tag b₀)) x∈(sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks := by
    change (tag b₀) (i x)∈((Finset.univ : Finset α).map i).map (tag b₀)
    exact Finset.mem_map.mpr ⟨i x,Finset.mem_map.mpr ⟨x,Finset.mem_univ x,rfl⟩,rfl⟩
  have hy : (i.trans (tag b₀)) y∈(sampleGraph A hc hroom hd (G₀.map i) hclique ω).marks := by
    change (tag b₀) (i y)∈((Finset.univ : Finset α).map i).map (tag b₀)
    exact Finset.mem_map.mpr ⟨i y,Finset.mem_map.mpr ⟨y,Finset.mem_univ y,rfl⟩,rfl⟩
  rw [(sampleGraph A hc hroom hd (G₀.map i) hclique ω).adj_marked_iff hx hy]
  change (G₀.map i).Adj (i x) (i y) ↔ G₀.Adj x y
  exact mark_graph_adj i G₀ x y

/-- Equation (7) on every original marked subset, not merely those on
the selected phase or maximal faces themselves. -/
theorem lemma51_sample_marked_recognition
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K) (X : Finset α) :
    (sampleGraph A hc hroom hd (G₀.map i) hclique ω).recognitionCount (X.map (i.trans (tag b₀)))=faceLoss K X := by
  rw [← Finset.map_map i (tag b₀) X]
  have hX : X.map i⊆(Finset.univ : Finset α).map i :=
    Finset.map_subset_map.mpr (Finset.subset_univ X)
  have hK := mark_faces_hereditary i K hhered
  have hcount := A.toPhaseData_recognitionCount (G₀.map i) hclique
    (packedBijections A (permutedPalettes hc hroom ω.1)
      (chosenBijections A hc hroom hd ω)) hK (X.map i) hX
  have hface : faceLoss (K.map (markFaceEmbedding i)) (X.map i)=faceLoss K X :=
    mark_faces_loss i K X
  exact hcount.trans hface

/-- For the actual selected conditions, the loss of any original marked
subset is exactly its original face maximum. -/
theorem lemma51_sample_marked_loss
    (HH : (sampleGraph A hc hroom hd (G₀.map i) hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h)
    (TT : (sampleGraph A hc hroom hd (G₀.map i) hclique ω).Types HH)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hh : Fintype.card α≤h) (X : Finset α) :
    loss (sampleGraph A hc hroom hd (G₀.map i) hclique ω).graph ((X.map (i.trans (tag b₀))) : Set (Vertices (Block E m) d))=faceLoss K X := by
  let phaseNonempty : Nonempty (Phases (Block E m) d) := by
    obtain ⟨π,_⟩ := TT.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  have hX : (X.map (i.trans (tag b₀))).card≤h := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ X).trans hh
  rw [(sampleGraph A hc hroom hd (G₀.map i) hclique ω).loss_exact HH rfl _ hX]
  exact lemma51_sample_marked_recognition K G₀ i hc hroom A hd hclique ω hhered X

end DoubleCritical.SpecialForms
