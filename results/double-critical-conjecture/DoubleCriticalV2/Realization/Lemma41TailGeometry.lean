module

public import DoubleCriticalV2.Realization.Lemma41RootFullRealization
public import DoubleCriticalV2.Probability.RootTailEventTransfer
import Lean.Elab.Tactic.Omega

/-! Fixed dimension and eventual existence for revised Lemma 4.1.
The already chosen special-set certificate is accepted unchanged by
the first theorem. Later wrappers choose special geometry at any fixed
qualifying d, then remove the scalar certificate via a universal tail. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem lemma41_root_tail_sample_facts
    (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : RootPhaseSamples A,
      let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : D.RootTypes H,
      ∃ _S : D.Separators H,
        H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) ∧
        T.blockType=incidenceCopyType (E:=E) (m:=m) ∧
        Lemma41RootSampleFacts hc hroom A hd G hclique ω H T := by
  have hlow := cert.lower
  have hd4 : 4≤d := by omega
  have hpow : d-1<(3:ℕ)^(d-1) := Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hm12 : 12≤m := by rw [hm,MGeneral]; omega
  have hq5 : q=5*d := by simpa only [qGeneral] using hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact lemma41_root_selected_sample hc hroom A hd G hclique hd4 hm12 hmin hpos hM hparam hhered
    (root_bad_recognition_tail hc hroom A hd G hclique cert hD hm)
    (root_bad_diffuse_tail hc hroom A hd G hclique cert hD hm)
    (root_bad_coverage_tail hc hroom A hd G hclique cert hD hm)
    (root_bad_missing_tail hc hroom A hd G hclique cert hD hm hq)

end DoubleCritical.SpecialForms

namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe v

theorem lemma51_marked_special_geometry_at_dimension
    {α : Type v} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (d : ℕ) (hempty : ∅∈K)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hd : 10*max 3 (Fintype.card α)+K.card+10≤d) :
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      Nonempty (SpecialSetCertificate b₀
        ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α))) := by
  classical
  let h := max 3 (Fintype.card α)
  have hh : Fintype.card α≤h := le_max_right _ _
  have hh3 : 3≤h := le_max_left _ _
  obtain ⟨i⟩ := lemma51_mark_embedding hh hd
  let b₀ : Block (Lemma51Field d) (MGeneral d) :=
    (⟨0,by unfold MGeneral; omega⟩,Sum.inl (0,0))
  have hM : ((Finset.univ : Finset α).map i).card≤h := by
    rw [Finset.card_map,Finset.card_univ]
    exact hh
  have hC : 10*h+(K.map (markFaceEmbedding i)).card+10≤d := by
    rw [mark_faces_card]
    exact hd
  obtain ⟨A⟩ := special_sets_exist b₀ ((Finset.univ : Finset α).map i)
    (K.map (markFaceEmbedding i)) h hh3 hM
    (mark_faces_inside i K) (mark_faces_empty i K hempty)
    (mark_faces_singleton i K hsingle) hC
  exact ⟨i,b₀,⟨A⟩⟩

theorem lemma41_marked_realization_at_dimension
    {α : Type v} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α) (d : ℕ)
    (hempty : ∅∈K) (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y)
    (hdim : 10*max 3 (Fintype.card α)+K.card+10≤d)
    (cert : RootTailCertificate d (max 3 (Fintype.card α))) :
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
  obtain ⟨i,b₀,⟨A⟩⟩ := lemma51_marked_special_geometry_at_dimension K d hempty hsingle hdim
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
  obtain ⟨ω,H,T,S,hW,hT,hfacts⟩ := lemma41_root_tail_sample_facts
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

theorem lemma41_marked_realization_eventually
    {α : Type v} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hempty : ∅∈K) (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d →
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
  obtain ⟨d₁,H⟩ := eventual_root_tail_certificate (max 3 (Fintype.card α))
  refine ⟨max d₁ (10*max 3 (Fintype.card α)+K.card+10),?_⟩
  intro d hd
  exact lemma41_marked_realization_at_dimension K G₀ d hempty hsingle hhered hKclique
    ((le_max_right _ _).trans hd) (H d ((le_max_left _ _).trans hd))

end DoubleCritical.SpecialForms
