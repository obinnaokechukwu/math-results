module

public import DoubleCritical.Lemma51SpecialGeometry
public import DoubleCriticalV2.Realization.Lemma41RootSampleSelection
public import DoubleCritical.Lemma51MarkedTransport
import Lean.Elab.Tactic.Omega

/-! Full V2 Lemma 4.1 marked and separate unmarked dimension-96
realization. Geometry and exact field sizes are reused; the common
sample now has two random factors and deterministic incidence-copy types.
All four bad-event bounds and the exact new root type proof are imported. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u

theorem lemma41_marked_realization
    {α : Type u} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hempty : ∅∈K) (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ d : ℕ,
      10*max 3 (Fintype.card α)+K.card+10≤d ∧
      GeneralNumericCertificate d (max 3 (Fintype.card α)) ∧
      (∀ e : ℕ,10*max 3 (Fintype.card α)+K.card+10≤e →
        GeneralNumericCertificate e (max 3 (Fintype.card α)) → d≤e) ∧
      let _fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
      let _fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      ∃ A : SpecialSetCertificate b₀ ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α)),
      ∃ hc : Fintype.card (Lemma51Field d)=2*lemma51Half d,
      ∃ hroom : (6*d+3)*3*qGeneral d≤lemma51Half d,
      ∃ hd : 1≤d,
      ∃ hclique : ∀ X∈K.map (markFaceEmbedding i),∀ x∈X,∀ y∈X,x≠y → (G₀.map i).Adj x y,
      ∃ ω : RootPhaseSamples A,
      let D := sampleGraph A hc hroom hd (G₀.map i) hclique (rootPhaseLift A ω)
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) (max 3 (Fintype.card α)),
      ∃ T : D.RootTypes H,
      ∃ _S : D.Separators H,
        H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) ∧
        T.blockType=incidenceCopyType (E:=Lemma51Field d) (m:=MGeneral d) ∧
        Lemma41RootSampleFacts hc hroom A hd (G₀.map i) hclique ω H T ∧
        D.marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) ∧
        (∀ x y : α, D.graph.Adj ((i.trans (tag b₀)) x) ((i.trans (tag b₀)) y) ↔ G₀.Adj x y) ∧
        (∀ X : Finset α, D.recognitionCount (X.map (i.trans (tag b₀)))=faceLoss K X) ∧
        (∀ X : Finset α, loss D.graph ((X.map (i.trans (tag b₀))) :
          Set (Vertices (Block (Lemma51Field d) (MGeneral d)) d))=faceLoss K X) ∧
        Fintype.card (Lemma51Field d)=DGeneral d ∧
        Fintype.card (Block (Lemma51Field d) (MGeneral d))=mGeneral d ∧
        Fintype.card (Phases (Block (Lemma51Field d) (MGeneral d)) d)=PGeneral d ∧
        Fintype.card (Vertices (Block (Lemma51Field d) (MGeneral d)) d)=nGeneral d := by
  obtain ⟨d,hd,cert,hmin,i,b₀,⟨A⟩⟩ := lemma51_marked_special_geometry K hempty hsingle
  refine ⟨d,hd,cert,hmin,?_⟩
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  have hd1 : 1≤d := by omega
  have hD : Fintype.card (Lemma51Field d)=DGeneral d := lemma51_field_card hd1
  have hc := hD.trans (lemma51_field_half hd1)
  have hroom : (6*d+3)*3*qGeneral d≤lemma51Half d := by
    simpa only [fGeneral] using lemma51_field_room hd1
  have hclique := mark_faces_clique i K G₀ hKclique
  have hh : Fintype.card α≤max 3 (Fintype.card α) := le_max_right _ _
  have hM : ((Finset.univ : Finset α).map i).card≤max 3 (Fintype.card α) := by
    rw [Finset.card_map,Finset.card_univ]
    exact hh
  have hpos : 1≤max 3 (Fintype.card α) := by omega
  obtain ⟨ω,H,T,S,hW,hT,hfacts⟩ := lemma41_root_general_sample_facts
    hc hroom A hd1 (G₀.map i) hclique cert hD rfl rfl hpos hM
    (mark_faces_hereditary i K hhered)
  have hblocks : Fintype.card (Block (Lemma51Field d) (MGeneral d))=mGeneral d := by
    rw [block_card,hD]
    unfold mGeneral
    ac_rfl
  have hphases : Fintype.card (Phases (Block (Lemma51Field d) (MGeneral d)) d)=PGeneral d :=
    actual_general_phase_count (d:=d) hD rfl
  have hvertices : Fintype.card (Vertices (Block (Lemma51Field d) (MGeneral d)) d)=nGeneral d := by
    change Fintype.card (Block (Lemma51Field d) (MGeneral d) × TernaryWord d)=nGeneral d
    rw [Fintype.card_prod,hblocks,ternary_word_card hd1]
    unfold nGeneral pGeneral
    ac_rfl
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field d) (MGeneral d)) d) := by
    obtain ⟨π,_⟩ := T.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  have hloss (X : Finset α) :
      loss (sampleGraph A hc hroom hd1 (G₀.map i) hclique (rootPhaseLift A ω)).graph
        ((X.map (i.trans (tag b₀))) : Set (Vertices (Block (Lemma51Field d) (MGeneral d)) d))=faceLoss K X := by
    have hX : (X.map (i.trans (tag b₀))).card≤max 3 (Fintype.card α) := by
      rw [Finset.card_map]
      exact (Finset.card_le_univ X).trans hh
    rw [(sampleGraph A hc hroom hd1 (G₀.map i) hclique (rootPhaseLift A ω)).loss_exact H rfl _ hX]
    exact lemma51_sample_marked_recognition K G₀ i hc hroom A hd1 hclique (rootPhaseLift A ω) hhered X
  exact ⟨i,b₀,A,hc,hroom,hd1,hclique,ω,H,T,S,hW,hT,hfacts,
    lemma51_sample_marked_image K G₀ i hc hroom A hd1 hclique (rootPhaseLift A ω),
    lemma51_sample_marked_adjacency K G₀ i hc hroom A hd1 hclique (rootPhaseLift A ω),
    lemma51_sample_marked_recognition K G₀ i hc hroom A hd1 hclique (rootPhaseLift A ω) hhered,
    hloss,hD,hblocks,hphases,hvertices⟩

theorem lemma41_unmarked_realization96 :
    let _fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
    let _fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
    ∃ b₀ : Block (Lemma51Field 96) (MGeneral 96),
    ∃ A : SpecialSetCertificate b₀ (∅ : Finset (TernaryWord 96))
      ({∅} : Finset (Finset (TernaryWord 96))) 3,
    ∃ hc : Fintype.card (Lemma51Field 96)=2*lemma51Half 96,
    ∃ hroom : (6*96+3)*3*qGeneral 96≤lemma51Half 96,
    ∃ hd : 1≤96,
    ∃ hclique : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),
      ∀ x∈X,∀ y∈X,x≠y → (⊥ : SimpleGraph (TernaryWord 96)).Adj x y,
    ∃ ω : RootPhaseSamples A,
    let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96)) hclique (rootPhaseLift A ω)
    ∃ H : D.Conditions (3^(96-1)) (9*3^(96-1)) (qGeneral 96) 3,
    ∃ T : D.RootTypes H,
    ∃ _S : D.Separators H,
      H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) ∧
      T.blockType=incidenceCopyType (E:=Lemma51Field 96) (m:=MGeneral 96) ∧
      Lemma41RootSampleFacts hc hroom A hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω H T ∧
      D.marks=∅ ∧ Fintype.card (Lemma51Field 96)=D96 ∧
      Fintype.card (Block (Lemma51Field 96) (MGeneral 96))=m96 ∧
      Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)=P96 ∧
      Fintype.card (Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)=n96 := by
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,⟨A⟩⟩ := lemma51_unmarked_special_geometry96
  have hd : 1≤96 := by decide
  have hDg : Fintype.card (Lemma51Field 96)=DGeneral 96 := lemma51_field_card hd
  obtain ⟨_hp,_hs,_hf,hq,hM,hD,_hh,hm,hP,hn⟩ := lemma51_parameters96
  have hc := hDg.trans (lemma51_field_half hd)
  have hroom : (6*96+3)*3*qGeneral 96≤lemma51Half 96 := by
    simpa only [fGeneral] using lemma51_field_room hd
  have hclique : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),
      ∀ x∈X,∀ y∈X,x≠y → (⊥ : SimpleGraph (TernaryWord 96)).Adj x y := by
    intro X hX x hx
    have he : X=∅ := Finset.mem_singleton.mp hX
    exact (Finset.notMem_empty x (he ▸ hx)).elim
  have hhered : ∀ X∈({∅} : Finset (Finset (TernaryWord 96))),∀ Y,Y⊆X →
      Y∈({∅} : Finset (Finset (TernaryWord 96))) := by
    intro X hX Y hY
    have he : X=∅ := Finset.mem_singleton.mp hX
    exact Finset.mem_singleton.mpr (Finset.subset_empty.mp (he ▸ hY))
  obtain ⟨ω,H,T,S,hW,hT,hfacts⟩ := lemma41_root_small96_sample_facts
    hc hroom A hd (⊥ : SimpleGraph (TernaryWord 96)) hclique
    (hDg.trans hD) hM rfl hq rfl (by simp) hhered
  have hblocks : Fintype.card (Block (Lemma51Field 96) (MGeneral 96))=mGeneral 96 := by
    rw [block_card,hDg]
    unfold mGeneral
    ac_rfl
  have hphases : Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)=PGeneral 96 :=
    actual_general_phase_count (d:=96) hDg rfl
  have vertexCount (d' : ℕ) (B : Type) [Fintype B] (hd' : 1≤d')
      (hb : Fintype.card B=mGeneral d') :
      Fintype.card (B × TernaryWord d')=nGeneral d' := by
    rw [Fintype.card_prod,hb,ternary_word_card hd']
    unfold nGeneral pGeneral
    ac_rfl
  have hvertices : Fintype.card (Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)=nGeneral 96 :=
    vertexCount 96 (Block (Lemma51Field 96) (MGeneral 96)) hd hblocks
  refine ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,hW,hT,hfacts,?_,hDg.trans hD,
    hblocks.trans hm,hphases.trans hP,hvertices.trans hn⟩
  change (∅ : Finset (TernaryWord 96)).map (tag b₀)=∅
  exact Finset.map_empty _

end DoubleCritical.SpecialForms
