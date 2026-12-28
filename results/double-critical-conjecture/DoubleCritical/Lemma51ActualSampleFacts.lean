module

public import DoubleCritical.ActualExactSelectedSample
public import DoubleCritical.Lemma51DeterministicFacts

/-! Two actual numerical cases of the four-property sample assembly.
One actual common sample supplies exact witness/type identities and
deterministic facts. Neither a later Lemma 5.2 request nor an extra
good-event hypothesis is used. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- Actual general numerical dimensions give the same exact selected sample
and its deterministic four properties. -/
theorem lemma51_actual_general_sample_facts
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  obtain ⟨ω,H,T,S,hW,hT⟩ := sample_with_actual_general_conditions_exact_realization
    hc hroom A hd G hclique cert hD hm hq hmin hM
  exact ⟨ω,H,T,S,hW,hT,lemma51_sample_facts hc hroom A hd G hclique ω H T hhered hM⟩

/-- Independent dimension-96 numerical branch with the exact same
deterministic four properties and preserved sample identities. -/
theorem lemma51_actual_small96_sample_facts
    (hD : Fintype.card E=DoubleCritical.ExplicitConstants.D96)
    (hm : m=DoubleCritical.ExplicitConstants.M96) (hd96 : d=96)
    (hq : q=DoubleCritical.ExplicitConstants.q96) (hh : h=3) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd G hclique ω H T := by
  obtain ⟨ω,H,T,S,hW,hT⟩ := sample_with_actual_small96_conditions_exact_realization
    hc hroom A hd G hclique hD hm hd96 hq hh hM
  exact ⟨ω,H,T,S,hW,hT,lemma51_sample_facts hc hroom A hd G hclique ω H T hhered hM⟩

end DoubleCritical.SpecialForms
