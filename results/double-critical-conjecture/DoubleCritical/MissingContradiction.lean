module

public import DoubleCritical.MissingWitnesses

/-! # The missing-bin contradiction (§6.1).
The spare colors are split into small classes and large classes assigned to
foreign bins. Every surviving missing-bin witness must be in one of these,
so the third deterministic condition excludes a positive missing count. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] [DecidableEq B] in
noncomputable def spareSmall : Finset (Fin k) := by
  classical
  exact (D.spareColors C H π).filter (fun c => ¬D.large (D.classVertices C c))

omit [Fintype P] [DecidableEq B] in
noncomputable def spareSmallUnion : Finset V := by
  classical
  exact (D.spareSmall C H π).biUnion (fun c => D.classVertices C c \ D.marks)

omit [Fintype P] [DecidableEq B] in
theorem spareSmallUnion_card_le :
    (D.spareSmallUnion C H π).card ≤ 199*(D.spareColors C H π).card := by
  classical
  have hc : (D.spareSmall C H π).card ≤ (D.spareColors C H π).card :=
    Finset.card_filter_le _ _
  have ha : (D.spareSmallUnion C H π).card ≤ (D.spareSmall C H π).card*199 :=
    Finset.card_biUnion_le_card_mul _ _ _ (by
      intro c hc
      have hsmall : ¬D.large (D.classVertices C c) := (Finset.mem_filter.mp hc).2
      unfold large at hsmall
      omega)
  omega

omit [Fintype P] [DecidableEq B] in
noncomputable def spareLarge : Finset (D.LargeColors C) := by
  classical
  exact Finset.univ.filter (fun c => c.val ∈ D.spareColors C H π)

omit [Fintype P] in
noncomputable def foreignBins : Finset (P × B) := by
  classical
  exact (D.spareLarge C H π).image (D.assignBin C H)

omit [Fintype P] [DecidableEq B] in
theorem spareLarge_card_le :
    (D.spareLarge C H π).card ≤ (D.spareColors C H π).card := by
  classical
  calc
    _ = ((D.spareLarge C H π).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card (by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp ha).2)

omit [Fintype P] in
theorem foreignBins_card_le :
    (D.foreignBins C H π).card ≤ (D.spareColors C H π).card :=
  Finset.card_image_le.trans (D.spareLarge_card_le C H π)

omit [Fintype P] in
theorem foreignBins_ne_phase (i : P × B) (hi : i ∈ D.foreignBins C H π) :
    i.1 ≠ π := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hi
  intro hphase
  have hp : a ∈ D.phaseLargeColors C H π :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,hphase]⟩
  have hr : a.val ∈ D.representedColors C H π :=
    Finset.mem_image.mpr ⟨a,hp,rfl⟩
  have hs : a.val ∈ D.spareColors C H π := (Finset.mem_filter.mp ha).2
  exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hr)

omit [Fintype P] in
theorem allMissingWitnesses_subset :
    D.allMissingWitnesses C H π ⊆ D.spareSmallUnion C H π ∪
      (D.unionWitnesses H.witness π (D.missingNames C H π) ∩ D.unionBins (D.foreignBins C H π)) := by
  classical
  intro x hx
  obtain ⟨b,hb,hx'⟩ := Finset.mem_biUnion.mp hx
  let v : ((X : Set V)ᶜ : Set V) := ⟨x,(Finset.mem_sdiff.mp hx').2⟩
  let d := C v
  have hsp : d ∈ D.spareColors C H π := D.missing_witness_spare C H π b hb hx'
  have hm : x ∈ D.classVertices C d := D.survivor_in_class C v
  have hmark : x ∉ D.marks := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2
  by_cases hl : D.large (D.classVertices C d)
  · let a : D.LargeColors C := ⟨d,hl⟩
    have ha : a ∈ D.spareLarge C H π := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsp⟩
    have ha' : D.assignBin C H a ∈ D.foreignBins C H π := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hbin : x ∈ D.bin (D.assignBin C H a).1 (D.assignBin C H a).2 :=
      D.class_subset_assigned C H a hm
    have hw : x ∈ H.witness π b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).1
    have hu : x ∈ D.unionWitnesses H.witness π (D.missingNames C H π) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨b,hb,hw⟩⟩
    have hf : x ∈ D.unionBins (D.foreignBins C H π) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨D.assignBin C H a,ha',hbin⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,hf⟩)
  · have hd : d ∈ D.spareSmall C H π := Finset.mem_filter.mpr ⟨hsp,hl⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨d,hd,Finset.mem_sdiff.mpr ⟨hm,hmark⟩⟩)

omit [Fintype P] in
theorem missing_zero_of_spare_bound (hX : X.card ≤ h)
    (hfrac : 4*(D.missingNames C H π).card ≤ p)
    (hsp : (D.spareColors C H π).card ≤ (D.missingNames C H π).card) :
    (D.missingNames C H π).card = 0 := by
  classical
  by_contra hne
  let u := (D.missingNames C H π).card
  let foreign := ((D.unionWitnesses H.witness π (D.missingNames C H π)) ∩
      D.unionBins (D.foreignBins C H π)).card
  have hpos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hne
  have hs : (D.spareSmallUnion C H π).card ≤ 199*u :=
    (D.spareSmallUnion_card_le C H π).trans (by omega)
  have hu := Finset.card_le_card (D.allMissingWitnesses_subset C H π)
  have hU := Finset.card_union_le (D.spareSmallUnion C H π)
    ((D.unionWitnesses H.witness π (D.missingNames C H π)) ∩ D.unionBins (D.foreignBins C H π))
  have hl := D.allMissingWitnesses_card_ge C H π hX
  have hcount : (q-1-h)*u ≤ (D.spareSmallUnion C H π).card+foreign := by
    exact hl.trans (hu.trans hU)
  have hforeign := H.missing π (D.missingNames C H π) (D.foreignBins C H π)
    hpos hfrac ((D.foreignBins_card_le C H π).trans hsp) (D.foreignBins_ne_phase C H π)
  exact ClassArithmetic.missing_bin_contradiction q h u _ foreign hs hcount hforeign

end DoubleCritical.PhaseData
