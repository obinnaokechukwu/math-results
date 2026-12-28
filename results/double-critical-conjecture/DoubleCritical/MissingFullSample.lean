module

public import DoubleCritical.MissingLandingBridge
public import DoubleCritical.SequentialExposure
public import DoubleCritical.SampleAvoidanceBridge

/-! # Lift the exact missing-phase conditional count to the full sample.
Every sample decomposes bijectively into the fixed group permutations,
other-phase local permutations, and block bits, and the independent
missing-phase inverse local permutations. Thus this count includes
all samples, without restricting to success in any other event. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
variable (π : Phases (Block E m) d)

abbrev MissingHistory := GroupSamples E m d ×
  (∀ ρ : {ρ : Phases (Block E m) d // ρ≠π},∀ b : Block E m,
    Equiv.Perm (ordinarySet A ρ.val b)) × TypeSamples E m

noncomputable def missingHistorySample (a : MissingHistory A π) : PhaseSamples A := by
  classical
  exact (a.1,fun ρ b => if he : ρ=π then Equiv.refl _ else a.2.1 ⟨ρ,he⟩ b,a.2.2)

noncomputable def missingSplit : PhaseSamples A ≃ (MissingHistory A π × MissingPerms A π) where
  toFun ω := ((ω.1,fun ρ b=>ω.2.1 ρ.val b,ω.2.2), fun b=>(ω.2.1 π b).symm)
  invFun a := variedSample A (missingHistorySample A π a.1) π a.2
  left_inv ω := by
    classical
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext ρ b
        change replaceLocalPhase A π
          (missingHistorySample A π (ω.1,fun ρ b=>ω.2.1 ρ.val b,ω.2.2)).2.1
          (fun b=>(ω.2.1 π b).symm) ρ b=ω.2.1 ρ b
        by_cases he : ρ=π
        · subst ρ
          calc
            _ = ((ω.2.1 π b).symm).symm := replace_local_same A π _ _ b
            _ = _ := Equiv.symm_symm _
        · rw [replace_local_other A π _ _ he]
          simp [missingHistorySample,he]
      · rfl
  right_inv a := by
    classical
    rcases a with ⟨⟨g,l,bits⟩,τ⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext ρ b
          change replaceLocalPhase A π (missingHistorySample A π (g,l,bits)).2.1
            τ ρ.val b=l ρ b
          rw [replace_local_other A π _ _ ρ.property]
          simp [missingHistorySample,ρ.property]
        · rfl
    · funext b
      change (replaceLocalPhase A π (missingHistorySample A π (g,l,bits)).2.1 τ π b).symm=τ b
      calc
        _ = (τ b).symm.symm := congrArg Equiv.symm (replace_local_same A π _ _ b)
        _ = _ := Equiv.symm_symm _

/-- Every history has an embedding into the complete original sample by
filling just the selected-phase permutation coordinate with identities. -/
@[instance_reducible]
noncomputable def missingFullSampleHistoryFintype : Fintype (MissingHistory A π) := by
  classical
  exact @Fintype.ofInjective (MissingHistory A π) (PhaseSamples A)
    (phaseSamplesFintype A)
    (fun a => (missingSplit A π).symm (a,fun _ => Equiv.refl _))
    (by
      intro a b he
      exact congrArg Prod.fst ((missingSplit A π).symm.injective he))

attribute [local instance] missingFullSampleHistoryFintype missingLandingPermsFintype

variable (U : Finset (BinName (3^(d-1))))
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

noncomputable def fixedMissingBad : Finset (PhaseSamples A) := by
  classical
  exact Finset.univ.filter (fun ω =>
    (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
        (sampleWitnesses A hc hroom hd ω) π U)∩
        (sampleGraph A hc hroom hd G hclique ω).unionBins I).card)

open scoped Classical in
theorem fixed_missing_image_subset :
    (fixedMissingBad hc hroom A hd G hclique π U I).map (missingSplit A π).toEmbedding ⊆
      FiniteExposure.extendHistories Finset.univ (fun a=>
        conditionalMissingBad hc hroom A hd G hclique (missingHistorySample A π a) π U I) := by
  classical
  intro x hx
  obtain ⟨ω,hw,rfl⟩ := Finset.mem_map.mp hx
  let a := (missingSplit A π ω).1
  let τ := (missingSplit A π ω).2
  simp only [FiniteExposure.extendHistories,Finset.mem_biUnion]
  refine ⟨a,Finset.mem_univ _,Finset.mem_image.mpr ⟨τ,?_,rfl⟩⟩
  have he : variedSample A (missingHistorySample A π a) π τ=ω := by
    change (missingSplit A π).symm (missingSplit A π ω)=ω
    exact (missingSplit A π).left_inv ω
  have hw' : (q-200-h)*U.card≤
      (((sampleGraph A hc hroom hd G hclique ω).unionWitnesses
        (sampleWitnesses A hc hroom hd ω) π U)∩
        (sampleGraph A hc hroom hd G hclique ω).unionBins I).card := by
    simpa only [fixedMissingBad,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  simp only [conditionalMissingBad,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he]
  exact hw' 

/-- Literal full-product inequality for any *fixed* legal pair of lists.
The remaining union is over lists and phases, not over informative
conditioning of the other bad events. -/
theorem fixed_missing_ratio (hne : ∀ i∈I,i.1≠π) (hI : I.card≤U.card)
    (hu : 4*U.card≤3^(d-1)) :
    (fixedMissingBad hc hroom A hd G hclique π U I).card * 12^((q-200-h)*U.card) ≤
      2^(q*U.card)*Fintype.card (PhaseSamples A) := by
  classical
  let next (a : MissingHistory A π) :=
    conditionalMissingBad hc hroom A hd G hclique (missingHistorySample A π a) π U I
  have hf : ∀ a∈(Finset.univ : Finset (MissingHistory A π)),
      (next a).card*12^((q-200-h)*U.card)≤Fintype.card (MissingPerms A π)*2^(q*U.card) := by
    intro a _
    rw [Nat.mul_comm (Fintype.card (MissingPerms A π))]
    exact conditional_missing_ratio hc hroom A hd G hclique (missingHistorySample A π a) π U I hne hI hu
  have hcount := FiniteExposure.extend_history_count Finset.univ next _ _ hf
  have hsub := Finset.card_le_card (fixed_missing_image_subset hc hroom A hd G hclique π U I)
  rw [Finset.card_map] at hsub
  have he := (Nat.mul_le_mul_right (12^((q-200-h)*U.card)) hsub).trans hcount
  rw [Finset.card_univ] at he
  have hcard : Fintype.card (PhaseSamples A)=
      Fintype.card (MissingHistory A π)*Fintype.card (MissingPerms A π) :=
    (Fintype.card_congr (missingSplit A π)).trans
      (Fintype.card_prod (MissingHistory A π) (MissingPerms A π))
  rw [hcard,Nat.mul_comm (2^(q*U.card))]
  exact he

end DoubleCritical.SpecialForms
