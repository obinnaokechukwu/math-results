module

public import DoubleCritical.PhaseSampleSpace
public import DoubleCritical.SpecialPhaseSeparators
public import DoubleCritical.RecognitionFromBadEvents
public import DoubleCritical.TypeWitnesses
public import DoubleCritical.FiniteAvoidance

/-! # The exact five bad events and sample selection.
All bad events live in the same finite product sample space. If their
individual cardinal bounds are established by §6.3–6.6, D.FiniteAvoidance
constructs one common sample. Its PhaseData satisfies the literal
recognition, coverage, missing-bin, witness-type and witness-adjacency
conditions. The individual bounds are explicitly not proved here. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

open IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h)
variable (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

local notation "p" => 3^(d-1)
local notation "V" => Vertices (Block E m) d
local notation "P" => Phases (Block E m) d
local notation "B" => BinName p

def badType (ω : PhaseSamples A) : Prop :=
    ∃ π : P,∃ b : B,∃ i : Bool,
      ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x=i)).card≤1

def badCoverage (ω : PhaseSamples A) : Prop :=
    ∃ I : Finset (P×B),I.card≤10*p ∧
      (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*p ∧
      ∀ π : P,4*(I.filter (fun i => i.1=π)).card+p≤4*(9*p)

def badMissing (ω : PhaseSamples A) : Prop :=
    ∃ (π : P) (U : Finset B) (I : Finset (P×B)),
      1≤U.card ∧ 4*U.card≤p ∧ I.card≤U.card ∧
      (∀ i∈I,i.1≠π) ∧
      (q-200-h)*U.card≤
        (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
          (sampleWitnesses A hc hroom hd ω) π U)∩
          (sampleGraph A hc hroom hd G hclique ω).unionBins I).card

def badEvent (i : Fin 5) (ω : PhaseSamples A) : Prop :=
    match i.val with
    | 0 => badType hc hroom A hd ω
    | 1 => (sampleGraph A hc hroom hd G hclique ω).BadRecognition32
    | 2 => (sampleGraph A hc hroom hd G hclique ω).BadDiffuse200
    | 3 => badCoverage hc hroom A hd G hclique ω
    | _ => badMissing hc hroom A hd G hclique ω

noncomputable def badSets (i : Fin 5) : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (badEvent hc hroom A hd G hclique i)

theorem not_bad_of_not_mem (ω : PhaseSamples A) (i : Fin 5)
    (h : ω∉badSets hc hroom A hd G hclique i) :
    ¬badEvent hc hroom A hd G hclique i ω := by
  classical
  intro he
  exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

theorem sample_conditions_of_avoidance (ω : PhaseSamples A) (hM : M.card≤h)
    (hparam : 2*h≤10*p ∧ 200+h<q)
    (good : ∀ i : Fin 5, ω∉badSets hc hroom A hd G hclique i) :
    Nonempty ((sampleGraph A hc hroom hd G hclique ω).Conditions p (9*p) q h) := by
  classical
  let D := sampleGraph A hc hroom hd G hclique ω
  let W := sampleWitnesses A hc hroom hd ω
  have hrec : ¬D.BadRecognition32 := not_bad_of_not_mem hc hroom A hd G hclique ω 1 (good 1)
  have hdiff : ¬D.BadDiffuse200 := not_bad_of_not_mem hc hroom A hd G hclique ω 2 (good 2)
  have hcov : ¬badCoverage hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 3 (good 3)
  have hmiss : ¬badMissing hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 4 (good 4)
  refine ⟨{
    specialCard:=A.special_card,binCount:=by simp [BinName,Fintype.card_prod],
    markedCard:=by change A.globalMarks.card≤h; rw [A.global_marks_card]; exact hM,
    largeParameters:=hparam,witness:=W,witnessCard:=sample_witness_card A hc hroom hd ω,
    witnessSubset:=sample_witness_subset A hc hroom hd G hclique ω,
    witnessSpecial:=fun π b _ _ hv hw => sample_witness_adjacent A hc hroom hd G hclique ω π b hv hw,
    crossBinIntersection:=fun π ρ b c hne=>D.no_bad_cross_bin hrec hne b c,
    recognize:=fun S hs hl=>D.recognize_from_no_bad hrec hdiff S hs hl,
    coverage:=?_,missing:=?_}⟩
  · intro I hi hu
    by_contra hn
    exact hcov ⟨I,hi,hu,fun π=>le_of_not_gt (fun he=>hn ⟨π,he⟩)⟩
  · intro π U I h₁ h₂ h₃ h₄
    by_contra hn
    exact hmiss ⟨π,U,I,h₁,h₂,h₃,h₄,le_of_not_gt hn⟩

/-- Keep the exact designated witness function in the resulting structure,
so the bit certificate uses the same sampled witnesses, not arbitrary
witnesses with the right cardinality. -/
theorem sample_conditions_exact_witness (ω : PhaseSamples A) (hM : M.card≤h)
    (hparam : 2*h≤10*p ∧ 200+h<q)
    (good : ∀ i : Fin 5,ω∉badSets hc hroom A hd G hclique i) :
    ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions p (9*p) q h,
      H.witness=sampleWitnesses A hc hroom hd ω := by
  classical
  let D := sampleGraph A hc hroom hd G hclique ω
  let W := sampleWitnesses A hc hroom hd ω
  have hrec : ¬D.BadRecognition32 := not_bad_of_not_mem hc hroom A hd G hclique ω 1 (good 1)
  have hdiff : ¬D.BadDiffuse200 := not_bad_of_not_mem hc hroom A hd G hclique ω 2 (good 2)
  have hcov : ¬badCoverage hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 3 (good 3)
  have hmiss : ¬badMissing hc hroom A hd G hclique ω := not_bad_of_not_mem hc hroom A hd G hclique ω 4 (good 4)
  let H : D.Conditions p (9*p) q h := {
    specialCard:=A.special_card,binCount:=by simp [BinName,Fintype.card_prod],
    markedCard:=by change A.globalMarks.card≤h; rw [A.global_marks_card]; exact hM,
    largeParameters:=hparam,witness:=W,witnessCard:=sample_witness_card A hc hroom hd ω,
    witnessSubset:=sample_witness_subset A hc hroom hd G hclique ω,
    witnessSpecial:=fun π b _ _ hv hw => sample_witness_adjacent A hc hroom hd G hclique ω π b hv hw,
    crossBinIntersection:=fun π ρ b c hne=>D.no_bad_cross_bin hrec hne b c,
    recognize:=fun S hs hl=>D.recognize_from_no_bad hrec hdiff S hs hl,
    coverage:=by intro I hi hu; by_contra hn; exact hcov ⟨I,hi,hu,fun π=>le_of_not_gt (fun he=>hn ⟨π,he⟩)⟩,
    missing:=by intro π U I h₁ h₂ h₃ h₄; by_contra hn; exact hmiss ⟨π,U,I,h₁,h₂,h₃,h₄,le_of_not_gt hn⟩ }
  exact ⟨H,rfl⟩

theorem sample_with_all_conditions (hd4 : 4≤d) (hp : 2≤p) (hmin : 1≤h) (hpos : h<p)
    (hM : M.card≤h) (hparam : 2*h≤10*p ∧ 200+h<q)
    (small : ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤Fintype.card (PhaseSamples A)) :
    ∃ ω : PhaseSamples A,∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions p (9*p) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  classical
  let _ : Nonempty (PhaseSamples A) := phase_samples_nonempty A
  obtain ⟨ω,good⟩ := FiniteAvoidance.five_small_bad_sets (badSets hc hroom A hd G hclique) small
  obtain ⟨H,hW⟩ := sample_conditions_exact_witness hc hroom A hd G hclique ω hM hparam good
  have htype : ¬badType hc hroom A hd ω := not_bad_of_not_mem hc hroom A hd G hclique ω 0 (good 0)
  refine ⟨ω,H,⟨{blockType:=ω.2.2,witnessesBoth:=?_,eachVertexSpecial:=?_,specialAtLeastTwo:=hp}⟩,?_⟩
  · intro π b i
    rw [hW]
    change 2 ≤ ((sampleWitnesses A hc hroom hd ω π b).filter (fun x => sampleType A ω x = i)).card
    by_contra hn
    exact htype ⟨π,b,i,by omega⟩
  · intro v
    obtain ⟨π,_,_,hv,_⟩ := A.special_twice hd4 v
    exact ⟨π,hv⟩
  · exact ⟨A.toSeparators G hclique
      (packedBijections A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω))
      hd4 hmin hpos H⟩

end DoubleCritical.SpecialForms
