module

public import DoubleCriticalV2.Realization.RootPhaseBitProperty
public import DoubleCriticalV2.Realization.IncidenceCopyRootTypes
public import DoubleCritical.Lemma51DeterministicFacts

/-! V2 deterministic partition facts for one exact selected two-factor
sample. The existing intact optimal palette theorem is type-independent.
The remaining event estimates and successful selection are separate. -/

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
variable (ω : RootPhaseSamples A)

local notation "p" => 3^(d-1)
local notation "V" => Vertices (Block E m) d
local notation "P" => Phases (Block E m) d
local notation "B" => BinName p
local notation "D" => sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)

variable (H : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).Conditions
  (3^(d-1)) (9*3^(d-1)) q h)
variable (T : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).RootTypes H)

/-- Exact V2 Lemma 4.1(3). Each bin's actual class has at least q
vertices, including a root-side witness. The palette bijection
also enumerates the other p colors by distinct special vertices. -/
theorem lemma41_root_optimal_bin_classes (C₀ : (D).graph.Coloring (Fin (p+9*p))) :
    ∃ π : P,∃ pal : (B⊕((D).special π)) ≃ Fin (p+9*p),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈(D).bin π b) ∧
      (∀ b, q≤((Finset.univ : Finset V).filter (fun x => C₀ x=pal (Sum.inl b))).card ∧
        ∃ x : V,C₀ x=pal (Sum.inl b) ∧
          T.blockType ((D).block x)=T.blockType ((D).root π)) ∧
      ∀ x : ((D).special π),C₀ x.val=pal (Sum.inr x) := by
  obtain ⟨π,pal,hbin,hwit,hsp⟩ :=
    lemma51_intact_palette hc hroom A hd G hclique (rootPhaseLift A ω) H C₀
  refine ⟨π,pal,hbin,?_,hsp⟩
  intro b
  have hsub : H.witness π b⊆((Finset.univ : Finset V).filter
      (fun x => C₀ x=pal (Sum.inl b))) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hwit b x hx⟩
  have hcard := (H.witnessCard π b).symm.le.trans (Finset.card_le_card hsub)
  obtain ⟨x,hx,ht⟩ := T.witnessRoot π b
  exact ⟨hcard,x,hwit b x hx,ht⟩

/-- Deterministic consequences on the actual graph and its actual
witnesses. In particular every witness has the root type, as in V2's
copy assignment, rather than V1's random both-type certificate. -/
structure Lemma41RootSampleFacts : Prop where
  binOverlap : ∀ (π ρ : P) (b c : B),π≠ρ → (((D).bin π b)∩((D).bin ρ c)).card≤32
  binSize : ∀ (π : P) (b : B),q≤((D).bin π b).card
  witnessCount : ∀ (π : P) (b : B),(H.witness π b).card=q
  witnessInBin : ∀ (π : P) (b : B),H.witness π b⊆(D).bin π b
  witnessAdjacent : ∀ (π : P) (b : B) (x y : V),
    x∈H.witness π b → y∈(D).special π → (D).graph.Adj x y
  witnessRootType : ∀ (π : P) (b : B) (x : V),x∈H.witness π b →
    T.blockType ((D).block x)=T.blockType ((D).root π)
  typeSize : ∀ i : Bool,2*(9*p)≤((Finset.univ : Finset V).filter
    (fun x => T.blockType ((D).block x)=i)).card
  chromatic : chi (D).graph=p+9*p
  optimal : ∀ C₀ : (D).graph.Coloring (Fin (p+9*p)),
    ∃ π : P,∃ pal : (B⊕((D).special π)) ≃ Fin (p+9*p),
      (∀ b x,C₀ x=pal (Sum.inl b) → x∈(D).bin π b) ∧
      (∀ b,q≤((Finset.univ : Finset V).filter (fun x => C₀ x=pal (Sum.inl b))).card ∧
        ∃ x : V,C₀ x=pal (Sum.inl b) ∧
          T.blockType ((D).block x)=T.blockType ((D).root π)) ∧
      ∀ x : ((D).special π),C₀ x.val=pal (Sum.inr x)
  loss : ∀ X : Finset V,X.card≤h → loss (D).graph (X : Set V)=(D).recognitionCount X
  exactMarkedLoss : ∀ (X : Finset (TernaryWord d)),X⊆M →
    DoubleCritical.loss (D).graph ((X.map (tag b₀)) : Set V)=faceLoss C X
  bit : BitProperty (D).graph ((D).rootVertexType H T)

theorem lemma41_root_sample_facts
    (S : (D).Separators H)
    (hW : H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω))
    (hT : T.blockType=incidenceCopyType (E:=E) (m:=m))
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) (hM : M.card≤h) :
    Lemma41RootSampleFacts hc hroom A hd G hclique ω H T := by
  let phaseNonempty : Nonempty P := by
    obtain ⟨π,_⟩ := T.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  refine ⟨H.crossBinIntersection,?_,H.witnessCard,H.witnessSubset,H.witnessSpecial,
    ?_,T.typeVerticesAtLeast,(D).chi_exact H rfl,
    lemma41_root_optimal_bin_classes hc hroom A hd G hclique ω H T,
    (D).loss_exact H rfl,?_,(D).bitProperty_of_root_conditions H T S rfl⟩
  · intro π b
    exact (H.witnessCard π b).symm.le.trans (Finset.card_le_card (H.witnessSubset π b))
  · intro π b x hx
    have hx' : x∈sampleWitnesses A hc hroom hd (rootPhaseLift A ω) π b := by
      rw [←hW]
      exact hx
    rw [hT]
    exact root_phase_witness_type A hc hroom hd ω π b hx'
  · intro X hX
    have hcard : (X.map (tag b₀)).card≤h := by
      rw [Finset.card_map]
      exact (Finset.card_le_card hX).trans hM
    rw [(D).loss_exact H rfl (X.map (tag b₀)) hcard]
    exact A.toPhaseData_recognitionCount G hclique
      (packedBijections A (permutedPalettes hc hroom (rootPhaseLift A ω).1)
        (chosenBijections A hc hroom hd (rootPhaseLift A ω))) hhered X hX

end DoubleCritical.SpecialForms
