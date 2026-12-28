module

public import DoubleCritical.CoverageRepresentatives
public import DoubleCritical.CoverageTailProduct
public import DoubleCritical.CoverageSelectedNames

/-! # Actual list of names, uniform masks, and independent draws.
These objects are tied to the same finite sample space and list I as
`badCoverage`; they are not abstract replacement coverage events. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "J" => P×Fin m
local notation "Z" => Fin m×TernaryWord d
-- The list and dimension bound are explicit binders below.

omit [Field E] in
theorem actual_name_fraction (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π : P,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    (@Fintype.card (Phases (Block E m) d → BinName (3^(d-1)))
      (@Pi.instFintype (Phases (Block E m) d) (fun _ => BinName (3^(d-1)))
        inferInstance inferInstance (fun _ => inferInstance)) : ℝ)/100≤(uncoveredVectors (show P → Finset B from selectedNames I)).card := by
  classical
  have hs : Fintype.card B=9*3^(d-1) := by simp [BinName,Fintype.card_prod]
  apply uncovered_vector_fraction (show P → Finset B from selectedNames I) (by rw [hs]; positivity)
  · intro π
    rw [selected_names_card,hs]
    have he:=hphase π
    omega
  · rw [selected_name_sum,hs]; omega

omit [Field E] in
noncomputable def uncoveredMasks (hd : 1≤d) (T : (Phases (Block E m) d × Fin m) → Finset (BinName (3^(d-1)))) : Finset Z := by
  classical
  exact Finset.univ.filter (fun z=>∀ π : P,wordPosition (d:=d) hd z.2∉T (π,z.1))

omit [Field E] in
noncomputable def coverageMaskBad (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset (∀ _j : Phases (Block E m) d × Fin m,FixedMasks (selectedFamily I _j)) := by
  classical
  exact Finset.univ.filter (fun t=>(uncoveredMasks hd (fun j=>(t j).val)).card≤2000*3^(d-1))

omit [Field E] in
noncomputable def groupCurry : GroupSamples E m d ≃ (J→Equiv.Perm B) where
  toFun σ:=fun j=>σ j.1 j.2
  invFun τ:=fun π c=>τ (π,c)
  left_inv σ:=rfl
  right_inv τ:=by funext j; cases j; rfl

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem rep_uncovered_mask (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (τ : GroupSamples E m d) :
    repUncovered (hd:=hd) (I:=I) τ = uncoveredMasks hd (fun j=>pullbackMask (selectedFamily I j) (groupCurry τ j)) := by
  apply Finset.ext
  intro z
  have hrep : z ∈ repUncovered (hd:=hd) (I:=I) τ ↔
      ∀ π : P, (π,extendedName hd τ π z.1 z.2)∉I := by
    simp only [repUncovered,Finset.mem_filter,Finset.mem_univ,true_and]
  have hmask : z ∈ uncoveredMasks hd (fun j=>pullbackMask (selectedFamily I j) (groupCurry τ j)) ↔
      ∀ π : P, wordPosition (d:=d) hd z.2∉pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) := by
    simp only [uncoveredMasks,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [hrep,hmask]
  constructor
  · intro hz π hn
    have he := (mem_pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) (wordPosition (d:=d) hd z.2)).mp hn
    change extendedName hd τ π z.1 z.2∈selectedNames I π at he
    exact hz π ((selected_name_mem I π _).mp he)
  · intro hz π hn
    apply hz π
    apply (mem_pullbackMask (selectedFamily I (π,z.1)) (groupCurry τ (π,z.1)) (wordPosition (d:=d) hd z.2)).mpr
    change extendedName hd τ π z.1 z.2∈selectedNames I π
    exact (selected_name_mem I π _).mpr hn

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem rep_bad_count (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (τ : GroupSamples E m d) :
    (repUncovered (hd:=hd) (I:=I) τ).card≤2000*3^(d-1) ↔
      groupCurry τ∈(permFixedEvent (show J→Finset B from selectedFamily I) (coverageMaskBad hd I) : Finset (J→Equiv.Perm B)) := by
  rw [rep_uncovered_mask]
  simp only [permFixedEvent,coverageMaskBad,Finset.mem_filter,Finset.mem_univ,true_and,fixedMaskFamily,fixedMask]

omit [Field E] in
/-- The independent unrestricted draw experiment corresponding to each
position and each phase; all columns outside wordPosition remain sampled. -/
noncomputable def coverageDrawBad (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) : Finset ((Phases (Block E m) d × Fin m) → BinName (3^(d-1)) → BinName (3^(d-1))) := by
  classical
  exact Finset.univ.filter (fun f=>(uncoveredMasks hd (drawMaskFamily (selectedFamily I) f)).card≤2000*3^(d-1))

open scoped Classical in
omit [Field E] [DecidableEq E] in
theorem fixed_draw_subset_coverage (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) :
    (drawFixedEvent (show J→Finset B from selectedFamily I) (coverageMaskBad hd I) : Finset (J→B→B))⊆coverageDrawBad hd I := by
  intro f hf
  simp only [drawFixedEvent,Finset.mem_filter,Finset.mem_univ,true_and] at hf
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hf
  simp only [coverageDrawBad,Finset.mem_filter,Finset.mem_univ,true_and]
  change (fun j => (t j).val) = drawMaskFamily (selectedFamily I) f at he
  rw [←he]
  simpa only [coverageMaskBad,Finset.mem_filter,Finset.mem_univ,true_and] using ht

end DoubleCritical.SpecialForms
