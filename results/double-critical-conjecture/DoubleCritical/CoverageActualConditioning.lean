module

public import DoubleCritical.CoverageActualTail

/-! # Actual fixed-list coverage bound in the complete original sample.
First transfer the exact uniform-mask condition to the unrestricted draw
probability, then take the full Cartesian product over all local maps
and bits. No prior bad-event success is required. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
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
local notation "J" => P×Fin m
local notation "Ξ" => (J→Equiv.Perm B)
local notation "Ω" => PhaseSamples A
-- The list is an explicit binder below, as in the actual CAM and Rep owners.

noncomputable def listCoverageFactor : ℝ :=
    ((Fintype.card B+1:ℕ):ℝ)^(Fintype.card J)*
      Real.exp (((2000*3^(d-1):ℕ):ℝ)-((3*3^(d-1)*m:ℕ):ℝ)/200)

/-- Complete finite permutation-grid enumeration, with no restriction on draws. -/
@[instance_reducible]
noncomputable def conditioningPermsFintype : Fintype Ξ := by
  classical
  exact @Pi.instFintype (Phases (Block E m) d × Fin m)
    (fun _ => Equiv.Perm (BinName (3^(d-1)))) inferInstance inferInstance
    (fun _ => @Equiv.instFintype (BinName (3^(d-1))) (BinName (3^(d-1)))
      inferInstance inferInstance inferInstance inferInstance)

attribute [local instance] conditioningPermsFintype

open scoped Classical in
omit [Field E] in
theorem representative_mask_bound (hd : 1≤d)
    (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((permFixedEvent (selectedFamily I) (coverageMaskBad hd I)).card:ℝ)≤
      (Fintype.card Ξ:ℝ)*listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  let drawF : Fintype (J→B→B) :=
    @Pi.instFintype (Phases (Block E m) d × Fin m)
      (fun _ => BinName (3^(d-1)) → BinName (3^(d-1)))
      (Classical.decEq (Phases (Block E m) d × Fin m)) inferInstance
      (fun _ => @Pi.instFintype (BinName (3^(d-1))) (fun _ => BinName (3^(d-1)))
        inferInstance inferInstance (fun _ => inferInstance))
  let S : J→Finset B := selectedFamily I
  let T := coverageMaskBad hd I
  have hc' := conditioning_transfer S T
  have hs := Finset.card_le_card (fixed_draw_subset_coverage hd I)
  have ht := actual_draw_tail hd I hI hphase
  have hp : (0:ℝ)<(Fintype.card (J→B→B):ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (J→B→B) from ⟨fun _ x=>x⟩)
  apply (le_of_mul_le_mul_right (a:=(Fintype.card (J→B→B):ℝ)) ?_ hp)
  calc
    _ ≤ (Fintype.card Ξ:ℝ)*((Fintype.card B+1:ℕ):ℝ)^(Fintype.card J)*
          ((drawFixedEvent S T).card:ℝ) := by exact_mod_cast hc'
    _ ≤ (Fintype.card Ξ:ℝ)*((Fintype.card B+1:ℕ):ℝ)^(Fintype.card J)*
          ((coverageDrawBad hd I).card:ℝ) := by
          apply mul_le_mul_of_nonneg_left (by exact_mod_cast hs); positivity
    _ ≤ (Fintype.card Ξ:ℝ)*((Fintype.card B+1:ℕ):ℝ)^(Fintype.card J)*
          ((Fintype.card (J→B→B):ℝ)*Real.exp (((2000*3^(d-1):ℕ):ℝ)-((3*3^(d-1)*m:ℕ):ℝ)/200)) := by
          apply mul_le_mul_of_nonneg_left ht; positivity
    _ = _ := by unfold listCoverageFactor; ring

abbrev CoverageHistory := LocalSamples A × TypeSamples E m

/-- Enumerate every local-map/bit history by its injection into the full
sample with the group-permutation coordinate fixed to the identity. -/
@[instance_reducible]
noncomputable def conditioningHistoryFintype : Fintype (CoverageHistory A) := by
  classical
  exact @Fintype.ofInjective (CoverageHistory A) (PhaseSamples A) (phaseSamplesFintype A)
    (fun z => ((fun _ _ => Equiv.refl _),z))
    (by intro x y he; exact congrArg (fun ω : PhaseSamples A => ω.2) he)

attribute [local instance] conditioningHistoryFintype

/-- A joint bijection reorders all local maps, bits and full group
permutations, using the representative extension equivalence for each
fixed local history. Therefore the sigma map remains a uniform product. -/
noncomputable def coverageSampleEquiv : Ω ≃ (CoverageHistory A × Ξ) where
  toFun ω := (ω.2,groupCurry (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1))
  invFun z := ((coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) z.1.1).symm (groupCurry.symm z.2),z.1)
  left_inv ω := by
    let f := coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1
    let c := groupCurry (E:=E) (m:=m) (d:=d)
    change ((f.symm (c.symm (c (f ω.1))),ω.2) : Ω)=ω
    refine Prod.ext ?_ ?_
    · change f.symm (c.symm (c (f ω.1)))=ω.1
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    · rfl
  right_inv z := by
    let f := coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) z.1.1
    let c := groupCurry (E:=E) (m:=m) (d:=d)
    change ((z.1,c (f (f.symm (c.symm z.2)))) : CoverageHistory A × Ξ)=z
    refine Prod.ext ?_ ?_
    · rfl
    · change c (f (f.symm (c.symm z.2)))=z.2
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

noncomputable def fixedCoverageBad (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω=>
    (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*3^(d-1))

open scoped Classical in
theorem fixed_coverage_image_subset (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) :
    (fixedCoverageBad hc hroom A hd G hclique I).map (coverageSampleEquiv hc hroom A hd).toEmbedding⊆
      (Finset.univ : Finset (CoverageHistory A)) ×ˢ
        (permFixedEvent (show J→Finset B from selectedFamily I) (coverageMaskBad hd I) : Finset Ξ) := by
  classical
  intro z hz
  obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hz
  have hω' : (Finset.univ \ (sampleGraph A hc hroom hd G hclique ω).unionBins I).card≤2000*3^(d-1) := by
    simpa only [fixedCoverageBad,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  have hr := (representative_uncovered_count (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd)
    (G:=G) (hclique:=hclique) (I:=I) ω).trans hω'
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,(rep_bad_count hd I
    (coveragePermEquiv (hc:=hc) (hroom:=hroom) (A:=A) (hd:=hd) ω.2.1 ω.1)).mp hr⟩

theorem fixed_coverage_bound (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((fixedCoverageBad hc hroom A hd G hclique I).card:ℝ)≤
      (Fintype.card Ω:ℝ)*listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  have hsub := Finset.card_le_card (fixed_coverage_image_subset hc hroom A hd G hclique I)
  rw [Finset.card_map,Finset.card_product,Finset.card_univ] at hsub
  have hb := representative_mask_bound hd I hI hphase
  have hΩ : Fintype.card Ω=Fintype.card (CoverageHistory A)*Fintype.card Ξ := by
    calc
      _ = Fintype.card (CoverageHistory A × Ξ) := Fintype.card_congr (coverageSampleEquiv hc hroom A hd)
      _ = _ := Fintype.card_prod (CoverageHistory A) Ξ
  rw [hΩ,Nat.cast_mul,mul_assoc]
  calc
    _ ≤ (Fintype.card (CoverageHistory A):ℝ)*((permFixedEvent (selectedFamily I) (coverageMaskBad hd I)).card:ℝ) :=
      by exact_mod_cast hsub
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end DoubleCritical.SpecialForms
