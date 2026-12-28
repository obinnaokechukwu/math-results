module

public import DoubleCritical.LargeClassAssignment

/-! # Disjoint represented-bin and special-clique colors (§6.1).
Count every represented bin class and every surviving special vertex
without double counting. The remaining colors are exactly a finite
complement, of size at most the number of missing bins. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] [DecidableEq B] in
noncomputable def phaseLargeColors : Finset (D.LargeColors C) := by
  classical
  exact Finset.univ.filter (fun c => (D.assignBin C H c).1 = π)

omit [Fintype P] [DecidableEq B] in
noncomputable def representedColors : Finset (Fin k) := by
  classical
  exact (D.phaseLargeColors C H π).image Subtype.val

omit [Fintype P] in
noncomputable def representedBins : Finset (P × B) :=
  (D.assignedBins C H).filter (fun i => i.1 = π)

omit [Fintype P] in
theorem representedBins_eq_image :
    D.representedBins C H π = (D.phaseLargeColors C H π).image (D.assignBin C H) := by
  classical
  ext i
  constructor
  · intro hi
    have h₁ := (Finset.mem_filter.mp hi).1
    have h₂ := (Finset.mem_filter.mp hi).2
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h₁
    exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hc] using h₂⟩,hc⟩
  · intro hi
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,he⟩,?_⟩
    exact he ▸ (Finset.mem_filter.mp hc).2

omit [Fintype P] in
theorem representedBins_card_le_colors :
    (D.representedBins C H π).card ≤ (D.representedColors C H π).card := by
  classical
  rw [D.representedBins_eq_image C H π, representedColors,
    Finset.card_image_of_injective _ Subtype.val_injective]
  exact Finset.card_image_le

omit [Fintype P] in
theorem representedBins_card_le_total :
    (D.representedBins C H π).card ≤ s := by
  classical
  let f : P × B → B := Prod.snd
  have hinj : Set.InjOn f (D.representedBins C H π : Set (P × B)) := by
    intro a ha b hb hab
    have h₁ : a.1 = π := (Finset.mem_filter.mp ha).2
    have h₂ : b.1 = π := (Finset.mem_filter.mp hb).2
    exact Prod.ext (h₁.trans h₂.symm) hab
  have he := Finset.card_image_iff.mpr hinj
  rw [← he]
  exact le_trans ((D.representedBins C H π).image f).card_le_univ (le_of_eq H.binCount)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
noncomputable def survivingSpecialColors : Finset (Fin k) := by
  classical
  exact (Finset.univ : Finset (↥(D.special π \ X : Finset V))).image
    (fun a => C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩)

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem specialColoring_injective :
    Function.Injective (fun a : ↥(D.special π \ X : Finset V) => C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩) := by
  intro a b he
  apply Subtype.ext
  by_contra hne
  exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj
    ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ ⟨b.val,(Finset.mem_sdiff.mp b.property).2⟩ from
    D.special_clique π (Finset.mem_sdiff.mp a.property).1 (Finset.mem_sdiff.mp b.property).1 hne) he

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem survivingSpecialColors_card :
    (D.survivingSpecialColors C π).card = (D.special π \ X).card := by
  classical
  unfold survivingSpecialColors
  rw [Finset.card_image_of_injective _ (D.specialColoring_injective C π)]
  rw [Finset.card_univ, Fintype.card_coe (D.special π \ X)]

omit [Fintype P] [DecidableEq B] in
theorem represented_special_disjoint :
    Disjoint (D.representedColors C H π) (D.survivingSpecialColors C π) := by
  classical
  apply Finset.disjoint_left.mpr
  intro d hd hs
  obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hd
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
  have hphase : (D.assignBin C H c).1 = π := (Finset.mem_filter.mp hc).2
  have hmem : a.val ∈ D.classVertices C c.val :=
    (D.mem_classVertices_iff C c.val a.val).mpr ⟨(Finset.mem_sdiff.mp a.property).2,ha.trans hce.symm⟩
  have hbin := D.class_subset_assigned C H c hmem
  rw [hphase] at hbin
  exact Finset.disjoint_left.mp (D.specialBinDisjoint π (D.assignBin C H c).2)
    (Finset.mem_sdiff.mp a.property).1 hbin

omit [Fintype P] [DecidableEq B] in
noncomputable def spareColors : Finset (Fin k) :=
  Finset.univ \ (D.representedColors C H π ∪ D.survivingSpecialColors C π)

omit [Fintype P] [DecidableEq B] in
theorem spareColors_card_add :
    (D.spareColors C H π).card + (D.representedColors C H π).card +
      (D.survivingSpecialColors C π).card = k := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ
    (D.representedColors C H π ∪ D.survivingSpecialColors C π))
  rw [Finset.card_union_of_disjoint (D.represented_special_disjoint C H π)] at hc
  change (D.spareColors C H π).card + _ = _ at hc
  rw [Finset.card_univ,Fintype.card_fin] at hc
  omega

end DoubleCritical.PhaseData
