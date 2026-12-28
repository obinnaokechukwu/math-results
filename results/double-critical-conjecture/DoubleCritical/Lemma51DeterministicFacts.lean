module

public import DoubleCritical.PhaseSampleSpace
public import DoubleCritical.ExactOptimalPalette
public import DoubleCritical.DeterministicLoss
public import DoubleCritical.TypeWitnesses

/-! Deterministic four-property consequences of one selected sample.
This module requires the actual selected Conditions and Types, not the
five event inequalities or their successful selection. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

local notation "p" => 3^(d-1)
local notation "V" => Vertices (Block E m) d
local notation "P" => Phases (Block E m) d
local notation "B" => BinName p

variable (ω : PhaseSamples A)
local notation "D" => sampleGraph A hc hroom hd G hclique ω
variable (H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h)

/-- The optimum is a genuine intact coloring; the empty-deletion view
does not change the color of a vertex. -/
theorem lemma51_intact_palette
    (C₀ : (D).graph.Coloring (Fin (p+9*p))) :
    ∃ π : P,∃ pal : (B ⊕ ((D).special π)) ≃ Fin (p+9*p),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈(D).bin π b) ∧
      (∀ b x,x∈H.witness π b → C₀ x=pal (Sum.inl b)) ∧
      ∀ x : ((D).special π),C₀ x.val=pal (Sum.inr x) := by
  let C₁ : (deleteVertices (D).graph ((∅ : Finset V) : Set V)).Coloring (Fin (p+9*p)) :=
    SimpleGraph.Coloring.mk (fun x=>C₀ x.val) (by
      intro x y ha he
      change (sampleGraph A hc hroom hd G hclique ω).graph.Adj x.val y.val at ha
      exact C₀.valid ha he)
  obtain ⟨pal⟩ := (D).exact_optimal_palette H C₁ rfl rfl
  refine ⟨pal.phase,pal.palette,?_,?_,?_⟩
  · intro b x hx
    exact (pal.ordinary b).1
      (((D).mem_classVertices_iff C₁ _ x).mpr ⟨by simp,hx⟩)
  · intro b x hx
    obtain ⟨_,he⟩ := ((D).mem_classVertices_iff C₁ _ x).mp ((pal.ordinary b).2 hx)
    exact he
  · intro x
    exact pal.special x

variable (T : (sampleGraph A hc hroom hd G hclique ω).Types H)

structure Lemma51SampleFacts : Prop where
  binOverlap : ∀ (π ρ : Phases (Block E m) d) (b c : BinName (3^(d-1))),π≠ρ → (((D).bin π b)∩((D).bin ρ c)).card≤32
  witnessCount : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))),(H.witness π b).card=q
  witnessInBin : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))),H.witness π b⊆(D).bin π b
  witnessAdjacent : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))) (x y : Vertices (Block E m) d),x∈H.witness π b → y∈(D).special π → (D).graph.Adj x y
  witnessBothTypes : ∀ (π : Phases (Block E m) d) (b : BinName (3^(d-1))) (i : Bool),
    2≤((H.witness π b).filter (fun x=>T.blockType ((D).block x)=i)).card
  chromatic : chi (D).graph=p+9*p
  optimal : ∀ C₀ : (D).graph.Coloring (Fin (p+9*p)),
    ∃ π : P,∃ pal : (B ⊕ ((D).special π)) ≃ Fin (p+9*p),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈(D).bin π b) ∧
      (∀ b x,x∈H.witness π b → C₀ x=pal (Sum.inl b)) ∧
      ∀ x : ((D).special π),C₀ x.val=pal (Sum.inr x)
  loss : ∀ X : Finset V,X.card≤h →
    loss (D).graph (X : Set V)=(D).recognitionCount X
  exactMarkedLoss : ∀ (X : Finset (TernaryWord d)),X⊆M →
    DoubleCritical.loss (D).graph ((X.map (tag b₀)) : Set V)=faceLoss C X

/-- Deterministic consequences of the one selected sample, without a
Lemma 5.2 request-system or final BitProperty assumption. -/
theorem lemma51_sample_facts
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) (hM : M.card≤h) :
    Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  let phaseNonempty : Nonempty P := by
    obtain ⟨π,_⟩ := T.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  refine ⟨H.crossBinIntersection,H.witnessCard,H.witnessSubset,H.witnessSpecial,
    T.witnessesBoth,(D).chi_exact H rfl,
    lemma51_intact_palette hc hroom A hd G hclique ω H,
    (D).loss_exact H rfl,?_⟩
  intro X hX
  have hcard : (X.map (tag b₀)).card≤h := by
    rw [Finset.card_map]
    exact (Finset.card_le_card hX).trans hM
  rw [(D).loss_exact H rfl (X.map (tag b₀)) hcard]
  exact A.toPhaseData_recognitionCount G hclique
    (packedBijections A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω))
    hhered X hX

end DoubleCritical.SpecialForms
