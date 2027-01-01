module

public import DoubleCriticalV2.Realization.Lemma41TailGeometry
public import DoubleCriticalV2.Realization.PublicPhaseRelabel
public import DoubleCriticalV2.Realization.PublicPhaseProjection

/-! Public abstract block, word, phase-label, and bin-name carriers.
Every supplied special set and marked trace is preserved by relabeling;
the incidence field and all random choices are internal proof data. -/

@[expose] public section
namespace DoubleCriticalV2

open DoubleCritical DoubleCritical.SpecialForms
open DoubleCritical.ExplicitGrowth

universe u v w z
variable {K : Type u} {W : Type v} {L : Type w}
variable [Fintype W] [DecidableEq W] [Fintype L]

/-- The special sets of §4.1 before choosing bins. The marked vertices
are a subset of one designated block, as in the manuscript. -/
structure PublicSpecialSkeleton (b₀ : K) (M : Finset W) (C : Finset (Finset W))
    (p h : ℕ) where
  localSet : K→L→Finset W
  localSize : ∀ k i,(localSet k i).card=p
  rootTraceFace : ∀ i,localSet b₀ i∩M∈C
  maximalOccurs : ∀ A,maximalFace C A → ∃ i,localSet b₀ i∩M=A
  rootSeparation : ∀ k x y,x≠y → 2≤(Finset.univ.filter
    (fun i : L=>x∈localSet k i ∧ y∉localSet k i)).card
  rootSparse : ∀ k i j,i≠j → (localSet k i∩localSet k j).card<p-h

variable {K' : Type z} [Fintype K'] [DecidableEq K']
variable {d h : ℕ} {b₀ : K} {M : Finset W} {C : Finset (Finset W)}
variable (A : PublicSpecialSkeleton (L:=L) b₀ M C (3^(d-1)) h)
variable (eK : K≃K') (eW : W≃TernaryWord d) (eL : L≃TernaryLevel d)

def publicSpecial_to_concrete :
    SpecialSetCertificate (eK b₀) (M.map eW.toEmbedding)
      (C.map (markFaceEmbedding eW.toEmbedding)) h where
  localSet := fun k i=>(A.localSet (eK.symm k) (eL.symm i)).map eW.toEmbedding
  localSize := by
    intro k i
    rw [Finset.card_map]
    exact A.localSize _ _
  rootTraceFace := by
    intro i
    rw [eK.symm_apply_apply,← Finset.map_inter]
    exact (mark_faces_mem_iff eW.toEmbedding C _).mpr (A.rootTraceFace (eL.symm i))
  maximalOccurs := by
    intro X hX
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_map.mp hX.1
    have hYmax : maximalFace C Y := by
      refine ⟨hY,?_⟩
      intro Z hZ hsub
      apply Finset.map_injective eW.toEmbedding
      exact hX.2 _ ((mark_faces_mem_iff eW.toEmbedding C Z).mpr hZ)
        (Finset.map_subset_map.mpr hsub)
    obtain ⟨i,hi⟩ := A.maximalOccurs Y hYmax
    refine ⟨eL i,?_⟩
    rw [eK.symm_apply_apply,eL.symm_apply_apply,← Finset.map_inter,hi]
    rfl
  rootSeparation := by
    classical
    intro k x y hxy
    have hne : eW.symm x≠eW.symm y := fun he=>hxy (eW.symm.injective he)
    have he :
        ((Finset.univ : Finset L).filter (fun i=>
          eW.symm x∈A.localSet (eK.symm k) i ∧ eW.symm y∉A.localSet (eK.symm k) i)).map
            eL.toEmbedding =
        (Finset.univ : Finset (TernaryLevel d)).filter (fun i=>
          x∈(A.localSet (eK.symm k) (eL.symm i)).map eW.toEmbedding ∧
          y∉(A.localSet (eK.symm k) (eL.symm i)).map eW.toEmbedding) := by
      ext i
      simp only [PhaseData.mem_equiv_finset_map,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [←he,Finset.card_map]
    exact A.rootSeparation _ _ _ hne
  rootSparse := by
    intro k i j hij
    rw [←Finset.map_inter,Finset.card_map]
    exact A.rootSparse _ _ _ (fun he=>hij (eL.symm.injective he))

end DoubleCriticalV2

namespace DoubleCriticalV2

open DoubleCritical DoubleCritical.SpecialForms
open DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants IncidencePlane

universe u₁ v₁ w₁ z₁
variable {K : Type u₁} {W : Type v₁} {L : Type w₁} {B : Type z₁}
variable [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
variable [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
variable {d h : ℕ} {b₀ : K} {M : Finset W} {C : Finset (Finset W)}
variable (A : PublicSpecialSkeleton (L:=L) b₀ M C (3^(d-1)) h)
variable (G : SimpleGraph W)

/-- The proof's public output contains exactly the input special sets,
block/root maps, and marked graph. The bins and type map are the only
new choices; all deterministic conclusions are the shared public facts. -/
def PublicPartitionFor : Prop :=
  ∃ D : PhaseData (K×W) (K×L) B K, ∃ β : K→Bool,
    D.block=Prod.fst ∧ D.root=Prod.fst ∧ D.marks=M.map (tag b₀) ∧
    D.markedGraph=G.comap Prod.snd ∧
    (∀ π : K×L,D.special π=(A.localSet π.1 π.2).map (tag π.1)) ∧
    D.PublicRequestFacts β (3^(d-1)) (9*3^(d-1)) (5*d) h

omit [DecidableEq L] [DecidableEq B] in
theorem public_partition_at_dimension
    (hh : 3≤h) (hM : M.card≤h)
    (hK : Fintype.card K=mGeneral d) (hW : Fintype.card W=3*3^(d-1))
    (hL : Fintype.card L=6*d+3) (hB : Fintype.card B=9*3^(d-1))
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (hclique : ∀ X∈C,∀ x∈X,∀ y∈X,x≠y → G.Adj x y)
    (hbranch : RootTailCertificate d h ∨ (d=96 ∧ h=3)) :
    PublicPartitionFor (B:=B) A G := by
  classical
  have hd : 1≤d := by
    rcases hbranch with H|H
    · have := H.lower
      omega
    · omega
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  have hD : Fintype.card (Lemma51Field d)=DGeneral d := lemma51_field_card hd
  have hcc := hD.trans (lemma51_field_half hd)
  have hroom : (6*d+3)*3*qGeneral d≤lemma51Half d := by
    simpa only [fGeneral] using lemma51_field_room hd
  let eK : K≃Block (Lemma51Field d) (MGeneral d) :=
    Fintype.equivOfCardEq (hK.trans
      (diffuse_general_blocks (E:=Lemma51Field d) (m:=MGeneral d) (d:=d) hD rfl).symm)
  let eW : W≃TernaryWord d := Fintype.equivOfCardEq (hW.trans (ternary_word_card hd).symm)
  let eL : L≃TernaryLevel d := Fintype.equivOfCardEq (hL.trans (phase_count_per_root (d:=d)).symm)
  let eB : B≃BinName (3^(d-1)) := Fintype.equivOfCardEq (by
    rw [hB]
    simp [BinName,Fintype.card_prod])
  let A' := publicSpecial_to_concrete A eK eW eL
  let G' := G.map eW.toEmbedding
  have hc' := mark_faces_clique eW.toEmbedding C G hclique
  have hh' := mark_faces_hereditary eW.toEmbedding C hhered
  have hM' : (M.map eW.toEmbedding).card≤h := by rwa [Finset.card_map]
  have hsample :
      ∃ ω : RootPhaseSamples A',
        let D := sampleGraph A' hcc hroom hd G' hc' (rootPhaseLift A' ω)
        ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) h,
        ∃ T : D.RootTypes H,
        ∃ _S : D.Separators H,
          H.witness=sampleWitnesses A' hcc hroom hd (rootPhaseLift A' ω) ∧
          T.blockType=incidenceCopyType (E:=Lemma51Field d) (m:=MGeneral d) ∧
          Lemma41RootSampleFacts hcc hroom A' hd G' hc' ω H T := by
    rcases hbranch with H|⟨hd96,hh3⟩
    · exact lemma41_root_tail_sample_facts hcc hroom A' hd G' hc' H hD rfl rfl
        (by omega) hM' hh'
    · obtain ⟨_,_,_,hq96,hM96,hD96,_,_,_,_⟩ := lemma51_parameters96
      have hD' : Fintype.card (Lemma51Field d)=D96 := hD.trans (by simpa only [hd96] using hD96)
      have hm' : MGeneral d=M96 := by simpa only [hd96] using hM96
      have hq' : qGeneral d=q96 := by simpa only [hd96] using hq96
      exact lemma41_root_small96_sample_facts hcc hroom A' hd G' hc'
        hD' hm' hd96 hq' hh3 hM' hh'
  obtain ⟨ω,H,T,S,_,_,F⟩ := hsample
  let D := sampleGraph A' hcc hroom hd G' hc' (rootPhaseLift A' ω)
  let eV := Equiv.prodCongr eK eW
  let eP := Equiv.prodCongr eK eL
  let R := D.publicRelabel eV.symm eP.symm eB.symm eK.symm
  have FP := lemma41_public_facts_of_sample hcc hroom A' hd G' hc' ω H T S F
  have FR := D.publicRelabel_facts eV.symm eP.symm eB.symm eK.symm FP
  refine ⟨R,(fun k=>T.blockType (eK k)),?_,?_,?_,?_,?_,?_⟩
  · funext x
    change eK.symm (eK x.1)=x.1
    exact eK.symm_apply_apply _
  · funext π
    change eK.symm (eK π.1)=π.1
    exact eK.symm_apply_apply _
  · ext x
    change x∈A'.globalMarks.map eV.symm.toEmbedding ↔ x∈M.map (tag b₀)
    rw [PhaseData.mem_equiv_finset_map,Equiv.symm_symm]
    change eV x∈(M.map eW.toEmbedding).map (tag (eK b₀)) ↔ x∈M.map (tag b₀)
    rw [Finset.map_map]
    have hcomp : eW.toEmbedding.trans (tag (eK b₀)) = (tag b₀).trans eV.toEmbedding := by
      apply Function.Embedding.ext
      intro y
      rfl
    rw [hcomp,←Finset.map_map]
    exact Finset.mem_map' eV.toEmbedding
  · ext x y
    change G'.Adj (eW x.2) (eW y.2) ↔ G.Adj x.2 y.2
    exact mark_graph_adj eW.toEmbedding G x.2 y.2
  · intro π
    ext x
    change x∈(A'.special (eP π)).map eV.symm.toEmbedding ↔
      x∈(A.localSet π.1 π.2).map (tag π.1)
    rw [PhaseData.mem_equiv_finset_map,Equiv.symm_symm]
    change eV x∈globalSpecial A'.localSet (eP π) ↔
      x∈globalSpecial A.localSet π
    rw [global_membership,global_membership]
    change (eK x.1=eK π.1 ∧
      eW x.2∈(A.localSet (eK.symm (eK π.1)) (eL.symm (eL π.2))).map eW.toEmbedding)
        ↔ x.1=π.1 ∧ x.2∈A.localSet π.1 π.2
    rw [eK.symm_apply_apply,eL.symm_apply_apply,PhaseData.mem_equiv_finset_map,eW.symm_apply_apply]
    exact and_congr ⟨fun he=>eK.injective he,fun he=>congrArg eK he⟩ Iff.rfl
  · simpa only [R,Equiv.symm_symm,qGeneral] using FR

end DoubleCriticalV2

namespace DoubleCriticalV2

open DoubleCritical DoubleCritical.SpecialForms DoubleCritical.ExplicitGrowth

universe u₂ v₂ w₂ z₂

/-- Public partition assertion on arbitrary finite carriers of the
prescribed sizes, for every supplied special skeleton. The flag is
true only in the independent unmarked dimension-96 assertion. -/
def PublicPartitionAt (d h : ℕ) (unmarked : Bool) : Prop :=
  ∀ (K : Type u₂) (W : Type v₂) (L : Type w₂) (B : Type z₂)
    [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W]
    [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B],
    Fintype.card K=mGeneral d → Fintype.card W=3*3^(d-1) →
    Fintype.card L=6*d+3 → Fintype.card B=9*3^(d-1) →
    ∀ (b₀ : K) (M : Finset W) (C : Finset (Finset W)),
      M.card≤h → (unmarked=true → M=∅) →
      (∀ X∈C,∀ Y,Y⊆X → Y∈C) →
      ∀ (G : SimpleGraph W),
        (∀ X∈C,∀ x∈X,∀ y∈X,x≠y → G.Adj x y) →
        ∀ (A : PublicSpecialSkeleton (L:=L) b₀ M C (3^(d-1)) h),
          PublicPartitionFor (B:=B) A G

/-- Revised Lemma 4.1, both the universal large-d tail and the unmarked
fixed96 branch. Only the original deterministic special data are inputs.
The field, palettes, sample, event estimates, and witness certificates
are internal to the proof, not hypotheses in this public head. -/
theorem lemma41 (h : ℕ) (hh : 3≤h) :
    (∃ d₀ : ℕ, ∀ d : ℕ, d₀≤d → PublicPartitionAt.{u₂,v₂,w₂,z₂} d h false) ∧
    PublicPartitionAt.{u₂,v₂,w₂,z₂} 96 3 true := by
  constructor
  · obtain ⟨d₀,H⟩ := eventual_root_tail_certificate h
    refine ⟨d₀,?_⟩
    intro d hd K W L B _ _ _ _ _ _ _ _ hK hW hL hB b₀ M C hM _ hhered G hclique A
    exact public_partition_at_dimension (B:=B) A G hh hM hK hW hL hB hhered hclique
      (Or.inl (H d hd))
  · intro K W L B _ _ _ _ _ _ _ _ hK hW hL hB b₀ M C hM _ hhered G hclique A
    exact public_partition_at_dimension (B:=B) A G (by decide) hM hK hW hL hB hhered hclique
      (Or.inr ⟨rfl,rfl⟩)

end DoubleCriticalV2
