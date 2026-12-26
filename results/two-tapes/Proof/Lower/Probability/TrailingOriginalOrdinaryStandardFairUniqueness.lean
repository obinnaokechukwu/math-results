module

public import TrailingOriginalOrdinaryStandardFairMeasure
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

/-! Identification of the actual constructed measure as the unique
standard fair product law by the literal prefix cylinders. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory FairPrefixMasks

def originalOrdinaryFairAtomFamily : Set (Set (Nat → Bool)) :=
  {A | ∃ (n : Nat) (seed : Nat → Bool), A = originalOrdinaryMaskSet (prefixMask seed n 0)}

/-- Nonempty intersection of two compatible literal prefix atoms is
the longer literal atom. -/
theorem original_ordinary_fair_atoms_isPiSystem : IsPiSystem originalOrdinaryFairAtomFamily := by
  rintro A ⟨n,s,rfl⟩ B ⟨d,t,rfl⟩ ⟨z,hz⟩
  have zs : ∀ j, j < n → z j = s j := (maskEventPred_prefix s z).mp hz.1
  have zt : ∀ j, j < d → z j = t j := (maskEventPred_prefix t z).mp hz.2
  by_cases short : n ≤ d
  · refine ⟨d,t,?_⟩
    ext x
    change (maskEventPred (prefixMask s n 0) x ∧ maskEventPred (prefixMask t d 0) x) ↔
      maskEventPred (prefixMask t d 0) x
    refine ⟨And.right,fun atT => ⟨?_,atT⟩⟩
    apply (maskEventPred_prefix s x).2
    intro j hj
    have jd : j < d := Nat.lt_of_lt_of_le hj short
    exact ((maskEventPred_prefix t x).1 atT j jd).trans ((zt j jd).symm.trans (zs j hj))
  · have order : d ≤ n := Nat.le_of_lt (lt_of_not_ge short)
    refine ⟨n,s,?_⟩
    ext x
    change (maskEventPred (prefixMask s n 0) x ∧ maskEventPred (prefixMask t d 0) x) ↔
      maskEventPred (prefixMask s n 0) x
    refine ⟨And.left,fun atS => ⟨atS,?_⟩⟩
    apply (maskEventPred_prefix t x).2
    intro j hj
    have jn : j < n := Nat.lt_of_lt_of_le hj order
    exact ((maskEventPred_prefix s x).1 atS j jn).trans ((zs j jn).symm.trans (zt j hj))

/-- Single prefix atoms already generate the actual standard product
σ-algebra; a genuine finite mask is a union of its accepted atoms. -/
theorem original_ordinary_fair_atoms_generate_product :
    (inferInstance : MeasurableSpace (Nat → Bool)) =
      MeasurableSpace.generateFrom originalOrdinaryFairAtomFamily := by
  rw [original_ordinary_product_sigma_generated_by_masks]
  apply le_antisymm
  · apply (MeasurableSpace.generateFrom_le_iff _).mpr
    rintro A ⟨⟨n,m⟩,rfl⟩
    let Accept := {w : Fin n → Bool // maskEventPred m (maskWordZeroComplete w)}
    let cell : Accept → Set (Nat → Bool) := fun w =>
      originalOrdinaryMaskSet (prefixMask (maskWordZeroComplete w.val) n 0)
    have exactUnion : originalOrdinaryMaskSet m = ⋃ w, cell w := by
      ext x
      constructor
      · intro hx
        obtain ⟨w,same,accepted⟩ := (maskEventPred_finite_union m x).1 hx
        refine Set.mem_iUnion.mpr ⟨⟨w,accepted⟩,?_⟩
        apply (maskEventPred_prefix (maskWordZeroComplete w) x).2
        intro ii hi
        exact (same ⟨ii,hi⟩).trans (maskWordZeroComplete_on w ii hi).symm
      · intro hx
        obtain ⟨w,within⟩ := Set.mem_iUnion.mp hx
        have hpref : ∀ j, j < n → x j = maskWordZeroComplete w.val j :=
          (maskEventPred_prefix (maskWordZeroComplete w.val) x).1 within
        exact (maskEventPred_finite_union m x).2
          ⟨w.val,fun j => (hpref j.val j.isLt).trans
            (maskWordZeroComplete_on w.val j.val j.isLt),w.property⟩
    rw [exactUnion]
    change MeasurableSet[MeasurableSpace.generateFrom originalOrdinaryFairAtomFamily] (⋃ w : Accept, cell w)
    refine MeasurableSet.iUnion (ι := Accept) (f := cell) fun w => ?_
    exact MeasurableSpace.measurableSet_generateFrom
      (show cell w ∈ originalOrdinaryFairAtomFamily from ⟨n,maskWordZeroComplete w.val,rfl⟩)
  · apply (MeasurableSpace.generateFrom_le_iff _).mpr
    rintro A ⟨n,s,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (show originalOrdinaryMaskSet (prefixMask s n 0) ∈ originalOrdinaryMaskFamily from
        ⟨⟨n,prefixMask s n 0⟩,rfl⟩)

/-- A measure on the actual product σ-algebra with the literal
ordinary fair prefix masses is exactly the constructed measure.
This characterizes the standard fair product without assuming a new law. -/
theorem original_ordinary_standard_fair_unique (ν : Measure (Nat → Bool))
    (atoms : ∀ (s : Nat → Bool) (n : Nat),
      ν (originalOrdinaryMaskSet (prefixMask s n 0)) =
        originalOrdinaryFairRationalValue (mkRat 1 (2^n))) :
    originalOrdinaryStandardFair = ν := by
  have covers : (⋃ _ : Nat, (Set.univ : Set (Nat → Bool))) = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      exact Set.mem_iUnion.mpr ⟨0,Set.mem_univ x⟩
  have whole : (Set.univ : Set (Nat → Bool)) ∈ originalOrdinaryFairAtomFamily := by
    refine ⟨0,(fun _ => false),?_⟩
    ext x
    change True ↔ maskEventPred (prefixMask (fun _ => false) 0 0) x
    simp [maskEventPred_prefix]
  refine Measure.ext_of_generateFrom_of_iUnion originalOrdinaryFairAtomFamily
    (fun _ : Nat => (Set.univ : Set (Nat → Bool))) original_ordinary_fair_atoms_generate_product
    original_ordinary_fair_atoms_isPiSystem covers (fun _ => whole) ?_ ?_
  · intro _
    rw [original_ordinary_standard_fair_univ]
    simp
  · rintro A ⟨n,s,rfl⟩
    exact (original_ordinary_standard_fair_prefix_atom s n).trans (atoms s n).symm

end TwoTapes.TrailingInput
