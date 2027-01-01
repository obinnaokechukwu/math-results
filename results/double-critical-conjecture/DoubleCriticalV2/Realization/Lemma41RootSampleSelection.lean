module

public import DoubleCriticalV2.Realization.Lemma41RootSampleFacts
public import DoubleCriticalV2.Probability.RootEventTransfer
public import DoubleCriticalV2.Probability.RootCoverageCertificate
import Lean.Elab.Tactic.Omega

/-! One common V2 sample gives the original graph Conditions, exact
designated witnesses, deterministic root types and separators. The four
actual event bounds are the only probability input. -/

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

/-- Extract the exact Conditions from just the four events in their V2
order. The old type event and old coverage event are never required. -/
theorem root_conditions_exact_witness (ω : RootPhaseSamples A) (hM : M.card≤h)
    (hparam : 2*h≤10*3^(d-1) ∧ 200+h<q)
    (good : ∀ i : Fin 4,ω∉rootFourBadSets hc hroom A hd G hclique i) :
    ∃ H : (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).Conditions
      (3^(d-1)) (9*3^(d-1)) q h,
      H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) := by
  classical
  let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
  let W := sampleWitnesses A hc hroom hd (rootPhaseLift A ω)
  have hrec : ¬D.BadRecognition32 := by
    intro hb
    have hn : ω∉rootPullbackBad hc hroom A hd G hclique 1 := good 0
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  have hdiff : ¬D.BadDiffuse200 := by
    intro hb
    have hn : ω∉rootPullbackBad hc hroom A hd G hclique 2 := good 1
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  have hcov : ¬rootBadCoverage hc hroom A hd G hclique ω := by
    intro hb
    have hn : ω∉rootBadCoverageSet hc hroom A hd G hclique := good 2
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  have hmiss : ¬badMissing hc hroom A hd G hclique (rootPhaseLift A ω) := by
    intro hb
    have hn : ω∉rootPullbackBad hc hroom A hd G hclique 4 := good 3
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  let H : D.Conditions (3^(d-1)) (9*3^(d-1)) q h := {
    specialCard:=A.special_card,binCount:=by simp [BinName,Fintype.card_prod],
    markedCard:=by change A.globalMarks.card≤h; rw [A.global_marks_card]; exact hM,
    largeParameters:=hparam,witness:=W,
    witnessCard:=sample_witness_card A hc hroom hd (rootPhaseLift A ω),
    witnessSubset:=sample_witness_subset A hc hroom hd G hclique (rootPhaseLift A ω),
    witnessSpecial:=fun π b _ _ hv hw => sample_witness_adjacent A hc hroom hd G hclique (rootPhaseLift A ω) π b hv hw,
    crossBinIntersection:=fun π ρ b c hne=>D.no_bad_cross_bin hrec hne b c,
    recognize:=fun S hs hl=>D.recognize_from_no_bad hrec hdiff S hs hl,
    coverage:=by intro I hi hu; by_contra hn; exact hcov ⟨I,hi,hu,fun π=>le_of_not_gt (fun he=>hn ⟨π,he⟩)⟩,
    missing:=by intro π U I h₁ h₂ h₃ h₄; by_contra hn; exact hmiss ⟨π,U,I,h₁,h₂,h₃,h₄,le_of_not_gt hn⟩ }
  exact ⟨H,rfl⟩

/-- A common selected sample from four finite bounds, with all identities
needed by the later marked/unmarked construction exposed verbatim. -/
theorem lemma41_root_selected_sample
    (hd4 : 4≤d) (hm12 : 12≤m) (hmin : 1≤h) (hpos : h<3^(d-1))
    (hM : M.card≤h) (hparam : 2*h≤10*3^(d-1) ∧ 200+h<q)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C)
    (hrec : 16*(rootPullbackBad hc hroom A hd G hclique 1).card≤Fintype.card (RootPhaseSamples A))
    (hdiff : 16*(rootPullbackBad hc hroom A hd G hclique 2).card≤Fintype.card (RootPhaseSamples A))
    (hcov : 16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A))
    (hmiss : 16*(rootPullbackBad hc hroom A hd G hclique 4).card≤Fintype.card (RootPhaseSamples A)) :
    ∃ ω : RootPhaseSamples A,
      let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : D.RootTypes H,
      ∃ _S : D.Separators H,
        H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) ∧
        T.blockType=incidenceCopyType (E:=E) (m:=m) ∧
        Lemma41RootSampleFacts hc hroom A hd G hclique ω H T := by
  obtain ⟨ω,good⟩ := root_four_event_avoidance hc hroom A hd G hclique hrec hdiff hcov hmiss
  obtain ⟨H,hW⟩ := root_conditions_exact_witness hc hroom A hd G hclique ω hM hparam good
  let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
  let T : D.RootTypes H := rootSampleTypes A hc hroom hd G hclique ω H hW hd4 hm12
  let S : D.Separators H :=
    A.toSeparators G hclique
      (packedBijections A (permutedPalettes hc hroom (rootPhaseLift A ω).1)
        (chosenBijections A hc hroom hd (rootPhaseLift A ω))) hd4 hmin hpos H
  have hT : T.blockType=incidenceCopyType (E:=E) (m:=m) := rfl
  exact ⟨ω,H,T,S,hW,hT,lemma41_root_sample_facts hc hroom A hd G hclique ω H T S hW hT hhered hM⟩

theorem lemma41_root_general_sample_facts
    (cert : GeneralNumericCertificate d h)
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
    (root_bad_recognition_general hc hroom A hd G hclique cert hD hm)
    (root_bad_diffuse_general hc hroom A hd G hclique cert hD hm)
    (root_bad_coverage_general_of_certificate hc hroom A hd G hclique cert hD hm)
    (root_bad_missing_general hc hroom A hd G hclique cert hD hm hq)

theorem lemma41_root_small96_sample_facts
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) (hM : M.card≤h)
    (hhered : ∀ X∈C,∀ Y,Y⊆X → Y∈C) :
    ∃ ω : RootPhaseSamples A,
      let D := sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : D.RootTypes H,
      ∃ _S : D.Separators H,
        H.witness=sampleWitnesses A hc hroom hd (rootPhaseLift A ω) ∧
        T.blockType=incidenceCopyType (E:=E) (m:=m) ∧
        Lemma41RootSampleFacts hc hroom A hd G hclique ω H T := by
  have hd4 : 4≤d := by omega
  have hpow : d-1<(3:ℕ)^(d-1) := Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hmin : 1≤h := by omega
  have hm12 : 12≤m := by rw [hm]; decide
  have hq0 : q=480 := hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact lemma41_root_selected_sample hc hroom A hd G hclique hd4 hm12 hmin hpos hM hparam hhered
    (root_bad_recognition_small96 hc hroom A hd G hclique hD hm hd96)
    (root_bad_diffuse_small96 hc hroom A hd G hclique hD hm hd96)
    (root_bad_coverage_small96 hc hroom A hd G hclique hD hm hd96)
    (root_bad_missing_small96 hc hroom A hd G hclique hD hm hd96 hq hh)

end DoubleCritical.SpecialForms
