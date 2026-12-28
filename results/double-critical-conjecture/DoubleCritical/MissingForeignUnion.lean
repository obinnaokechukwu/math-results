module

public import DoubleCritical.MissingPositions

/-! # §6.6 foreign-union exposure.
For fixed permutations (and arbitrary fixed witness phase θ), a
foreign list I covers at most |I| vertices per block because every
bin contains at most one vertex in a block. Use only the ordinary
vertices at the missing phase. The root is masked out, since it has
only 2p ordinary positions and no designated witness position.
Every other block has 3p ordinary positions, so |I|≤u≤p/4
gives the required 12-fold bound, including the empty root mask. -/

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
variable (ω : PhaseSamples A) (π : Phases (Block E m) d)
variable (I : Finset (Phases (Block E m) d×BinName (3^(d-1))))

noncomputable def foreignPositions (b : Block E m) : Finset (ordinarySet A π b) := by
  classical
  exact if b=π.1 then ∅ else
    Finset.univ.filter (fun x => (b,x.val)∈(sampleGraph A hc hroom hd G hclique ω).unionBins I)

theorem foreign_positions_card (b : Block E m) :
    (foreignPositions hc hroom A hd G hclique ω π I b).card≤I.card := by
  classical
  by_cases hb:b=π.1
  · simp [foreignPositions,hb]
  · let D := sampleGraph A hc hroom hd G hclique ω
    let U := foreignPositions hc hroom A hd G hclique ω π I b
    have hex (x : U) : ∃ i∈I,(b,x.val.val)∈D.bin i.1 i.2 := by
      have hx : x.val∈Finset.univ.filter (fun y : ordinarySet A π b => (b,y.val)∈D.unionBins I) := by
        simpa [U,foreignPositions,hb,D] using x.property
      simp only [PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and] at hx
      exact hx
    let f : U→I := fun x=>⟨Classical.choose (hex x),(Classical.choose_spec (hex x)).1⟩
    have hf : Function.Injective f := by
      intro x y he
      have hi : Classical.choose (hex x)=Classical.choose (hex y) := congrArg Subtype.val he
      have hx := (Classical.choose_spec (hex x)).2
      have hy := (Classical.choose_spec (hex y)).2
      rw [← hi] at hy
      have hxy := D.binAtMostOnePerBlock _ _ (b,x.val.val) (b,y.val.val) hx hy rfl
      exact Subtype.ext (Subtype.ext (congrArg Prod.snd hxy))
    have hc := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_coe] using hc

theorem foreign_positions_one_twelfth (b : Block E m) (u : ℕ) (hI : I.card≤u) (hu : 4*u≤3^(d-1)) :
    12*(foreignPositions hc hroom A hd G hclique ω π I b).card≤
      Fintype.card (ordinarySet A π b) := by
  classical
  by_cases hb:b=π.1
  · simp [foreignPositions,hb]
  · rw [Fintype.card_coe,ordinary_card A hd,ite_eq_right hb]
    have hcard := (foreign_positions_card hc hroom A hd G hclique ω π I b).trans hI
    omega

/-- Replace only the missing phase's local permutations by the inverses
of an independent fresh family. Every other phase-local coordinate is
retained exactly, as are every group permutation and every type bit. -/
noncomputable def replaceLocalPhase (θ : LocalSamples A)
    (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)) : LocalSamples A := by
  classical
  exact fun ρ b=>if he : ρ=π then he.symm ▸ (τ b).symm else θ ρ b

omit [Field E] [Fintype E] in
theorem replace_local_same (θ : LocalSamples A) (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    (b : Block E m) : replaceLocalPhase A π θ τ π b=(τ b).symm := by
  classical
  simp [replaceLocalPhase]

omit [Field E] [Fintype E] in
theorem replace_local_other (θ : LocalSamples A) (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    {ρ : Phases (Block E m) d} (hne : ρ≠π) (b : Block E m) :
    replaceLocalPhase A π θ τ ρ b=θ ρ b := by
  classical
  simp [replaceLocalPhase,hne]

noncomputable def variedSample (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b)) : PhaseSamples A :=
    (ω.1,replaceLocalPhase A π ω.2.1 τ,ω.2.2)

theorem other_phase_bin_fixed (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    {ρ : Phases (Block E m) d} (hne : ρ≠π) (n : BinName (3^(d-1))) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).bin ρ n=
      (sampleGraph A hc hroom hd G hclique ω).bin ρ n := by
  classical
  ext v
  change v∈packedBin A (permutedPalettes hc hroom (variedSample A ω π τ).1)
    (chosenBijections A hc hroom hd (variedSample A ω π τ)) ρ n ↔
      v∈packedBin A (permutedPalettes hc hroom ω.1) (chosenBijections A hc hroom hd ω) ρ n
  rw [mem_packedBin,mem_packedBin]
  have he (x : ordinarySet A ρ v.1) :
      (chosenBijections A hc hroom hd (variedSample A ω π τ) ρ v.1 x).val =
        (chosenBijections A hc hroom hd ω ρ v.1 x).val := by
    calc
      _ = (variedSample A ω π τ).1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1
            ((variedSample A ω π τ).2.1 ρ v.1 x)).val) :=
        chosen_name_formula A hc hroom hd (variedSample A ω π τ) ρ v.1 x
      _ = ω.1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1 ((ω.2.1 ρ v.1) x)).val) := by
        change ω.1 ρ v.1.1
          ((initialBijections A hc hroom hd ρ v.1
            ((replaceLocalPhase A π ω.2.1 τ ρ v.1) x)).val) = _
        exact congrArg (fun f : Equiv.Perm (ordinarySet A ρ v.1) =>
          ω.1 ρ v.1.1 ((initialBijections A hc hroom hd ρ v.1 (f x)).val))
          (replace_local_other A π ω.2.1 τ hne v.1)
      _ = _ := (chosen_name_formula A hc hroom hd ω ρ v.1 x).symm
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,(he x).symm.trans hn⟩
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,hx,(he x).trans hn⟩

theorem foreign_union_fixed (τ : ∀ b : Block E m,Equiv.Perm (ordinarySet A π b))
    (hne : ∀ i∈I,i.1≠π) :
    (sampleGraph A hc hroom hd G hclique (variedSample A ω π τ)).unionBins I=
      (sampleGraph A hc hroom hd G hclique ω).unionBins I := by
  classical
  ext v
  simp only [PhaseData.unionBins,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨i,hi,hm⟩
  · exact ⟨i,hi,other_phase_bin_fixed hc hroom A hd G hclique ω π τ (hne i hi) i.2 ▸ hm⟩
  · exact ⟨i,hi,(other_phase_bin_fixed hc hroom A hd G hclique ω π τ (hne i hi) i.2).symm ▸ hm⟩

end DoubleCritical.SpecialForms
