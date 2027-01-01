module

public import DoubleCriticalV2.Probability.RootCoverageBound
public import DoubleCritical.RecognitionActualNumeric
public import DoubleCritical.DiffuseActualNumeric96
public import DoubleCritical.DiffuseActualNumeric
public import DoubleCritical.MissingActualNumeric
public import DoubleCritical.FiniteAvoidance
import Mathlib.Tactic.FinCases

/-! The remaining unchanged combinatorial counts factor through the
actual V2 two-factor sample. The full old bit space is used only as a
counting identity and cancels exactly; the new probability space has no
random bits, no conditioning on the success of another event. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure
open ExplicitGrowth ExplicitConstants
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "Ω" => RootPhaseSamples A
local notation "T" => TypeSamples E m

noncomputable section

omit [Field E] in
def rootForget (ω : PhaseSamples A) : Ω := (ω.1,ω.2.1)

omit [Field E] in
def rootProductEquiv : Ω × T ≃ PhaseSamples A where
  toFun ω := (ω.1.1,ω.1.2,ω.2)
  invFun ω := (rootForget A ω,ω.2.2)
  left_inv := by rintro ⟨⟨g,l⟩,t⟩; rfl
  right_inv := by rintro ⟨g,l,t⟩; rfl

/-- Every old graph and witness list is determined by the first two
factors, including at the deterministic incidence-copy lift. -/
theorem root_forget_graph (ω : PhaseSamples A) :
    sampleGraph A hc hroom hd G hclique (rootPhaseLift A (rootForget A ω)) =
      sampleGraph A hc hroom hd G hclique ω := rfl

theorem root_forget_witness (ω : PhaseSamples A) :
    sampleWitnesses A hc hroom hd (rootPhaseLift A (rootForget A ω)) =
      sampleWitnesses A hc hroom hd ω := rfl

/-- Exact new finite event pulled back at the deterministic lift. -/
noncomputable def rootPullbackBad (i : Fin 5) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω => badEvent hc hroom A hd G hclique i (rootPhaseLift A ω))

/-- The old bad events 1,2,4 do not involve the random bit function.
No use of the old bad-type event or old coverage estimate. -/
theorem root_bad_event_invariant (i : Fin 5)
    (hi : i=1 ∨ i=2 ∨ i=4) (ω : PhaseSamples A) :
    badEvent hc hroom A hd G hclique i (rootPhaseLift A (rootForget A ω)) ↔
      badEvent hc hroom A hd G hclique i ω := by
  rcases hi with rfl|rfl|rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

omit [Field E] in
theorem root_type_samples_pos : 0<Fintype.card T :=
  Fintype.card_pos_iff.mpr ⟨fun _=>false⟩

/-- The old event has exactly card(T) copies of each actual V2 bad
sample. This is equality of finite sets, not an approximate conditional
bound or a product independence assumption about graph vertices. -/
theorem root_bad_event_product (i : Fin 5) (hi : i=1 ∨ i=2 ∨ i=4) :
    ((rootPullbackBad hc hroom A hd G hclique i) ×ˢ
      (Finset.univ : Finset T)).map (rootProductEquiv A).toEmbedding =
      badSets hc hroom A hd G hclique i := by
  classical
  ext ω
  constructor
  · intro hω
    obtain ⟨⟨z,t⟩,hz,he⟩ := Finset.mem_map.mp hω
    have hz' := (Finset.mem_product.mp hz).1
    have hh : badEvent hc hroom A hd G hclique i (rootPhaseLift A z) :=
      (Finset.mem_filter.mp hz').2
    have hf : rootForget A ω=z := by
      rw [←he]
      rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (root_bad_event_invariant hc hroom A hd G hclique i hi ω).mp (by rw [hf]; exact hh)⟩
  · intro hω
    have hh := (root_bad_event_invariant hc hroom A hd G hclique i hi ω).mpr
      (Finset.mem_filter.mp hω).2
    exact Finset.mem_map.mpr ⟨(rootForget A ω,ω.2.2),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_univ _⟩,(rootProductEquiv A).apply_symm_apply ω⟩

theorem root_bad_event_small (i : Fin 5) (hi : i=1 ∨ i=2 ∨ i=4)
    (hsmall : 16*(badSets hc hroom A hd G hclique i).card≤Fintype.card (PhaseSamples A)) :
    16*(rootPullbackBad hc hroom A hd G hclique i).card≤Fintype.card Ω := by
  classical
  have he := congrArg Finset.card (root_bad_event_product hc hroom A hd G hclique i hi)
  rw [Finset.card_map,Finset.card_product,Finset.card_univ] at he
  have hcard : Fintype.card Ω * Fintype.card T = Fintype.card (PhaseSamples A) :=
    (Fintype.card_prod Ω T).symm.trans (Fintype.card_congr (rootProductEquiv A))
  rw [←he,←hcard,←Nat.mul_assoc] at hsmall
  exact Nat.le_of_mul_le_mul_right hsmall (root_type_samples_pos (E:=E) (m:=m))

/-- Exact fixed96 recognition on Ω, using the previously verified
combinatorial and arithmetic count only through the bit-free equality. -/
theorem root_bad_recognition_small96 (hD : Fintype.card E=D96)
    (hm : m=M96) (hd96 : d=96) :
    16*(rootPullbackBad hc hroom A hd G hclique 1).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 1 (Or.inl rfl)
    (actual_bad_recognition_small96 A hc hroom hd G hclique hD hm hd96)

theorem root_bad_recognition_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 1).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 1 (Or.inl rfl)
    (actual_bad_recognition_general A hc hroom hd G hclique cert hD hm)

theorem root_bad_diffuse_small96 (hD : Fintype.card E=D96)
    (hm : m=M96) (hd96 : d=96) :
    16*(rootPullbackBad hc hroom A hd G hclique 2).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 2 (Or.inr (Or.inl rfl))
    (actual_bad_diffuse_small96 hc hroom A hd G hclique hD hm hd96)

theorem root_bad_diffuse_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 2).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 2 (Or.inr (Or.inl rfl))
    (actual_bad_diffuse_general hc hroom A hd G hclique cert hD hm)

theorem root_bad_missing_small96 (hD : Fintype.card E=D96)
    (hm : m=M96) (hd96 : d=96) (hq : q=q96) (hh : h=3) :
    16*(rootPullbackBad hc hroom A hd G hclique 4).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 4 (Or.inr (Or.inr rfl))
    (actual_bad_missing_small96_of_dimensions hc hroom A hd G hclique hD hm hd96 hq hh)

theorem root_bad_missing_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) (hq : q=qGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 4).card≤Fintype.card Ω :=
  root_bad_event_small hc hroom A hd G hclique 4 (Or.inr (Or.inr rfl))
    (actual_bad_missing_general hc hroom A hd G hclique cert hD hm hq)

/-- Literal four-event family in the revised manuscript order:
recognition, diffuse, new coverage, missing. The deterministic type
condition is handled separately by rootSampleTypes, not by a fifth event. -/
noncomputable def rootFourBadSets (i : Fin 4) : Finset Ω :=
  match i.val with
  | 0 => rootPullbackBad hc hroom A hd G hclique 1
  | 1 => rootPullbackBad hc hroom A hd G hclique 2
  | 2 => rootBadCoverageSet hc hroom A hd G hclique
  | _ => rootPullbackBad hc hroom A hd G hclique 4

/-- One common sample for the four events. Every bound is a cardinal
bound on the same actual Ω. No implication of the bounds themselves. -/
theorem root_four_event_avoidance
    (hrec : 16*(rootPullbackBad hc hroom A hd G hclique 1).card≤Fintype.card Ω)
    (hdiff : 16*(rootPullbackBad hc hroom A hd G hclique 2).card≤Fintype.card Ω)
    (hcov : 16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card Ω)
    (hmiss : 16*(rootPullbackBad hc hroom A hd G hclique 4).card≤Fintype.card Ω) :
    ∃ ω : Ω,∀ i : Fin 4,ω∉rootFourBadSets hc hroom A hd G hclique i := by
  classical
  let _ : Nonempty Ω := ⟨(fun _ _=>Equiv.refl _,fun _ _=>Equiv.refl _)⟩
  let bad := rootFourBadSets hc hroom A hd G hclique
  have hs (i : Fin 4) : 16*(bad i).card≤Fintype.card Ω := by
    fin_cases i
    · exact hrec
    · exact hdiff
    · exact hcov
    · exact hmiss
  have hb (s : Finset (Fin 4)) :
      16*(∑ i ∈ s,(bad i).card)≤s.card*Fintype.card Ω := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      have hh := hs i
      omega
  have hsum := hb (Finset.univ : Finset (Fin 4))
  have hFour : (Finset.univ : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_univ,Fintype.card_fin]
  rw [hFour] at hsum
  have hp : 0<Fintype.card Ω := Fintype.card_pos
  have ht : (∑ i : Fin 4,(bad i).card)<Fintype.card Ω := by omega
  obtain ⟨ω,hω⟩ := DoubleCritical.FiniteAvoidance.exists_avoiding_family
    (Finset.univ : Finset (Fin 4)) bad ht
  exact ⟨ω,fun i => hω i (Finset.mem_univ _)⟩

end

end DoubleCritical.SpecialForms
