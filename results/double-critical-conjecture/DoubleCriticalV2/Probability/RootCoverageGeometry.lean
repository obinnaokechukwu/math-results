module

public import DoubleCriticalV2.Realization.IncidenceCopyRootTypes
public import DoubleCritical.CoverageRepresentatives
public import DoubleCritical.CoverageSelectedNames
public import DoubleCriticalV2.Probability.HypergeomHistoryTransport
public import Mathlib.Logic.Equiv.Fintype

/-! V2 §5.5 exact geometry bridge. Root types are supplied by the shared
IncidenceCopyRootTypes interface; the actual uniform sample has only the
group and local permutation factors. The old random bit factor is not
counted. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure
open scoped BigOperators
open DoubleCritical.V2Coverage

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "r" => Fintype.card P
local notation "Ω" => RootPhaseSamples A

noncomputable section
local instance rootCoverageGeometryPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

/- Actual finite group permutation family, with full s-name permutations
including positions not in the representative block. -/
omit [Field E] in
@[instance_reducible] noncomputable def rootGroupSamplesFintype
    (E : Type u) [Fintype E] [DecidableEq E] (m d : ℕ) :
    Fintype (GroupSamples E m d) := by
  classical
  exact @Pi.instFintype (Phases (Block E m) d)
    (fun _ => Fin m→Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
    (fun _ => @Pi.instFintype (Fin m) (fun _ => Equiv.Perm (BinName (3^(d-1))))
      inferInstance inferInstance
      (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
        inferInstance inferInstance inferInstance inferInstance))

/- Local ordinary-vertex permutations only, exactly the independent
second factor of RootPhaseSamples. No random types. -/
omit [Field E] in
@[instance_reducible] noncomputable def rootLocalSamplesFintype
    (A : SpecialSetCertificate b₀ M C h) : Fintype (LocalSamples A) := by
  classical
  exact @Pi.instFintype (Phases (Block E m) d)
    (fun π => ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    inferInstance inferInstance
    (fun π => @Pi.instFintype (Block E m) (fun b => Equiv.Perm (ordinarySet A π b))
      inferInstance inferInstance
      (fun b => @Equiv.instFintype (ordinarySet A π b) (ordinarySet A π b)
        inferInstance inferInstance (Finset.fintypeCoeSort _) (Finset.fintypeCoeSort _)))

attribute [local instance] rootGroupSamplesFintype rootLocalSamplesFintype

omit [Field E] in
noncomputable instance rootPhaseSamplesFintype
    (A : SpecialSetCertificate b₀ M C h) : Fintype (RootPhaseSamples A) := by
  classical
  exact @instFintypeProd (GroupSamples E m d) (LocalSamples A)
    (rootGroupSamplesFintype E m d) (rootLocalSamplesFintype A)

omit [Field E] in
theorem root_phase_samples_card :
    Fintype.card Ω = Fintype.card (GroupSamples E m d)*Fintype.card (LocalSamples A) :=
  Fintype.card_prod _ _

/- Each representative receives all phases independently: transpose the
group grid using a fixed actual phase enumeration, then the exact nested
product equivalence. -/
omit [Field E] in
noncomputable def groupHistoryEquiv :
    GroupSamples E m d ≃ (Fin m→PhaseHistory B r) where
  toFun τ := fun c => historyEquiv (Equiv.Perm B) r
    (fun i => τ ((Fintype.equivFin P).symm i) c)
  invFun f := fun π c => (historyEquiv (Equiv.Perm B) r).symm (f c) (Fintype.equivFin P π)
  left_inv τ := by
    funext π c
    simp
  right_inv f := by
    funext c
    apply (historyEquiv (Equiv.Perm B) r).symm.injective
    simp only [Equiv.symm_apply_apply]
    funext i
    simp

/- The same fixed mask in each representative of a phase. Values outside
the phase index range are irrelevant and explicitly empty. -/
omit [Field E] in
noncomputable def phaseMask (I : Finset (P×B)) (j : ℕ) : Finset B :=
  if hj : j<r then selectedNames I ((Fintype.equivFin P).symm ⟨j,hj⟩) else ∅

omit [Field E] [DecidableEq E] in
theorem phaseMask_fin (I : Finset (P×B)) (j : Fin r) :
    phaseMask I j.val = selectedNames I ((Fintype.equivFin P).symm j) := by
  unfold phaseMask
  rw [dite_eq_left j.isLt]

/-- All 3p positions of one representative, including its special
positions if this block is the root. The preexisting repExtension fills
the positions that do not participate in the original ordinary sample. -/
noncomputable def representativePositions (d : ℕ) (hd : 1≤d) : Finset (BinName (3^(d-1))) :=
  (Finset.univ : Finset (TernaryWord d)).map (wordPosition hd)

theorem representative_positions_card (d : ℕ) (hd : 1≤d) :
    (representativePositions d hd).card=3*3^(d-1) := by
  rw [representativePositions,Finset.card_map,Finset.card_univ,ternary_word_card hd]

/- The independent history experiment's survivors in copy c are exactly
the enlarged representative survivors. -/
omit [Field E] [DecidableEq E] in
theorem afterPhases_groupHistory (I : Finset (P×B)) (τ : GroupSamples E m d) (c : Fin m) :
    afterPhases (phaseMask I) (representativePositions d hd) r
      ((groupHistoryEquiv (E:=E) (m:=m) (d:=d) τ) c) =
      ((Finset.univ : Finset (TernaryWord d)).filter
        (fun x => ∀ π : P,(π,extendedName hd τ π c x)∉I)).map (wordPosition hd) := by
  classical
  ext y
  change y ∈ afterPhases (phaseMask I) (representativePositions d hd) r
      (historyEquiv (Equiv.Perm B) r (fun i => τ ((Fintype.equivFin P).symm i) c)) ↔ _
  rw [afterPhases_mem_equiv]
  constructor
  · rintro ⟨hy,havoid⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    refine Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro π hπ
    have hh := havoid (Fintype.equivFin P π)
    rw [phaseMask_fin,Equiv.symm_apply_apply] at hh
    exact hh ((selected_name_mem I π _).mpr hπ)
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have hx' := (Finset.mem_filter.mp hx).2
    refine ⟨Finset.mem_map.mpr ⟨x,Finset.mem_univ _,rfl⟩,?_⟩
    intro j hj
    rw [phaseMask_fin] at hj
    exact hx' ((Fintype.equivFin P).symm j) ((selected_name_mem I _ _).mp hj)

/- Exact count transport over copies. No probability estimate is lost:
the enlarged sample consists of the same representative positions as
repUncovered. -/
omit [Field E] [DecidableEq E] in
theorem groupHistory_uncovered_count (I : Finset (P×B)) (τ : GroupSamples E m d) :
    totalUncovered (phaseMask I) (representativePositions d hd)
      (groupHistoryEquiv (E:=E) (m:=m) (d:=d) τ) =
    (repUncovered (hd:=hd) (I:=I) τ).card := by
  classical
  let R := repUncovered (hd:=hd) (I:=I) τ
  have hcard : (∑ c : Fin m,(R.filter (fun z => z.1=c)).card)=R.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter R (Finset.univ : Finset (Fin m)) Prod.fst]
    simp
  have hrow (c : Fin m) :
      ((R.filter (fun z => z.1=c)).card) =
      ((Finset.univ : Finset (TernaryWord d)).filter
        (fun x => ∀ π : P,(π,extendedName hd τ π c x)∉I)).card := by
    let e : TernaryWord d ↪ (Fin m×TernaryWord d) :=
      ⟨fun x => (c,x),fun x y hx => congrArg Prod.snd hx⟩
    have he : R.filter (fun z => z.1=c) =
      ((Finset.univ : Finset (TernaryWord d)).filter
        (fun x => ∀ π : P,(π,extendedName hd τ π c x)∉I)).map e := by
      ext z
      constructor
      · intro hz
        have hp := (Finset.mem_filter.mp hz).2
        refine Finset.mem_map.mpr ⟨z.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
        have hm : ∀ π : P,(π,extendedName hd τ π z.1 z.2)∉I := by
          simpa only [R,repUncovered,Finset.mem_filter,Finset.mem_univ,true_and]
            using (Finset.mem_filter.mp hz).1
        · simpa only [hp] using hm
        · exact Prod.ext hp.symm rfl
      · intro hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
        refine Finset.mem_filter.mpr ⟨?_,rfl⟩
        change (c,x) ∈ R
        simpa only [R,repUncovered,Finset.mem_filter,Finset.mem_univ,true_and] using
          (Finset.mem_filter.mp hx).2
    rw [he,Finset.card_map]
  unfold totalUncovered
  simp_rw [afterPhases_groupHistory hd I τ,Finset.card_map,←hrow]
  exact hcard

/-- Uniform pushforward of the actual complete two-factor Ω. Reuse the
verified root enlargement equivalence, with each local history exposed
before the full name permutation. -/
noncomputable def rootCoverageSampleEquiv :
    Ω ≃ (LocalSamples A × (Fin m→PhaseHistory B r)) where
  toFun ω := (ω.2,groupHistoryEquiv (E:=E) (m:=m) (d:=d)
    (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2 ω.1))
  invFun f := ((coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) f.1).symm
    ((groupHistoryEquiv (E:=E) (m:=m) (d:=d)).symm f.2),f.1)
  left_inv ω := by
    apply Prod.ext
    · simp
    · rfl
  right_inv f := by
    apply Prod.ext
    · rfl
    · simp

/-- Actual coverage failure for one allowable name list implies the
enlarged representatives' failure, at the same threshold. -/
theorem root_representative_uncovered_le (I : Finset (P×B)) (ω : Ω) :
    totalUncovered (phaseMask I) (representativePositions d hd)
      ((rootCoverageSampleEquiv hc hroom A hd ω).2) ≤
    (Finset.univ \ (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).unionBins I).card := by
  change totalUncovered (phaseMask I) (representativePositions d hd)
    (groupHistoryEquiv (E:=E) (m:=m) (d:=d)
      (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2 ω.1)) ≤ _
  rw [groupHistory_uncovered_count]
  exact representative_uncovered_count (hc:=hc) (hroom:=hroom) (A:=A)
    (hd:=hd) (G:=G) (hclique:=hclique) (I:=I) (rootPhaseLift A ω)

include hc hroom hd in
theorem rootCoverage_card :
    Fintype.card Ω =
      Fintype.card (LocalSamples A)*(Fintype.card (PhaseHistory B r))^m := by
  have hfun : Fintype.card (Fin m→PhaseHistory B r) =
      (Fintype.card (PhaseHistory B r))^m := by
    rw [Fintype.card_fun,Fintype.card_fin]
  calc
    _ = Fintype.card (LocalSamples A × (Fin m→PhaseHistory B r)) :=
      Fintype.card_congr (rootCoverageSampleEquiv hc hroom A hd)
    _ = _ := by rw [Fintype.card_prod,hfun]

end

end DoubleCritical.SpecialForms
