module

public import DoubleCriticalV2.Realization.PublicRequestFacts
public import DoubleCriticalV2.Realization.Lemma41RootSampleFacts

/-! Export the public partition facts from the actual selected sample.
No random or witness condition appears in the exported record. -/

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
variable (H : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).Conditions
  (3^(d-1)) (9*3^(d-1)) q h)
variable (T : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).RootTypes H)

theorem lemma41_public_facts_of_sample
    (S : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).Separators H)
    (F : Lemma41RootSampleFacts hc hroom A hd G hclique ω H T) :
    (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).PublicRequestFacts
      T.blockType (3^(d-1)) (9*3^(d-1)) q h := by
  let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
  change D.PublicRequestFacts T.blockType (3^(d-1)) (9*3^(d-1)) q h
  refine ⟨H.markedCard,H.specialCard,H.binCount,S.specialTwice,S.separateTwice,S.overlap,
    F.binSize,F.binOverlap,F.chromatic,F.loss,?_,F.typeSize⟩
  have hchi : chi D.graph=3^(d-1)+9*3^(d-1) := F.chromatic
  rw [hchi]
  intro C₀
  let C' : D.graph.Coloring (Fin (3^(d-1)+9*3^(d-1))) :=
    SimpleGraph.Coloring.mk (fun x=>C₀ ⟨x,by simp⟩) (by
      intro x y ha he
      have hm : (deleteVertices D.graph ((∅ : Finset (Vertices (Block E m) d)) : Set (Vertices (Block E m) d))).Adj
          ⟨x,by simp⟩ ⟨y,by simp⟩ := by
        change D.graph.Adj x y
        exact ha
      exact C₀.valid hm he)
  obtain ⟨π,pal,hbin,hsize,hsp⟩ := F.optimal C'
  let f : BinName (3^(d-1)) ↪ Fin (3^(d-1)+9*3^(d-1)) :=
    ⟨fun b=>pal (Sum.inl b),fun _ _ he=>Sum.inl.inj (pal.injective he)⟩
  have hclass (c : Fin (3^(d-1)+9*3^(d-1))) :
      D.classVertices C₀ c=(Finset.univ : Finset (Vertices (Block E m) d)).filter
        (fun x=>C' x=c) := by
    classical
    ext x
    rw [D.mem_classVertices_iff,Finset.mem_filter]
    constructor
    · rintro ⟨hx,he⟩
      exact ⟨Finset.mem_univ _,he⟩
    · rintro ⟨_,he⟩
      exact ⟨by simp,he⟩
  refine ⟨π,f,?_,?_,?_,?_⟩
  · intro b x hx
    rw [hclass] at hx
    exact hbin b x (Finset.mem_filter.mp hx).2
  · intro b
    rw [hclass]
    exact (hsize b).1
  · intro b
    obtain ⟨x,hx,ht⟩ := (hsize b).2
    refine ⟨x,?_ ,ht⟩
    rw [hclass]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  · intro c hn
    obtain ⟨a,ha⟩ := pal.surjective c
    rcases a with b|x
    · exact (hn ⟨b,ha⟩).elim
    · refine ⟨x.val,x.property,?_⟩
      rw [hclass]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hsp x).trans ha⟩

end DoubleCritical.SpecialForms
