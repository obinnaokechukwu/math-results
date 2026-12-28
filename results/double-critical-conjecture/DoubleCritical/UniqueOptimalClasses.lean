module

public import DoubleCritical.OptimalPhase

/-! # Exactly one represented class per bin (§6.1).
Since the represented-bin assignment has the same cardinality as its
domain at an optimum, it is injective on the recognized phase colors.
Surjectivity follows from the absence of missing bins. Every bin's
witnesses therefore belong to its one actual class. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in
theorem unique_color_assigned_bin (π : P)
    (hmissing : (D.missingNames C H π).card=0)
    (hrep : (D.representedColors C H π).card=s) (b : B) :
    ∃! c : D.LargeColors C, D.assignBin C H c=(π,b) := by
  classical
  have hb : b ∈ D.presentNames C H π := by
    by_contra hn
    have hmem : b ∈ D.missingNames C H π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩
    have hp := Finset.card_pos.mpr (show (D.missingNames C H π).Nonempty from ⟨b,hmem⟩)
    omega
  obtain ⟨i,hi,hib⟩ := Finset.mem_image.mp hb
  have hip : i.1=π := (Finset.mem_filter.mp hi).2
  have he : i=(π,b) := Prod.ext hip hib
  rw [D.representedBins_eq_image C H π] at hi
  obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hi
  have hbin : (D.representedBins C H π).card=s := by
    have h := D.missingNames_card_add C H π
    omega
  have hcolor : (D.phaseLargeColors C H π).card=s := by
    calc
      _ = (D.representedColors C H π).card := by
        rw [representedColors,Finset.card_image_of_injective _ Subtype.val_injective]
      _ = s := hrep
  have hcard : ((D.phaseLargeColors C H π).image (D.assignBin C H)).card =
      (D.phaseLargeColors C H π).card := by
    rw [← D.representedBins_eq_image C H π,hbin,hcolor]
  have hinj : Set.InjOn (D.assignBin C H) (D.phaseLargeColors C H π : Set (D.LargeColors C)) :=
    Finset.card_image_iff.mp hcard
  refine ⟨c,hce.trans he,?_⟩
  intro a ha
  have hm : a ∈ D.phaseLargeColors C H π :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ha]⟩
  exact hinj hm hc (ha.trans (hce.trans he).symm)

omit [Fintype P] in
/-- The exact bin class is contained in the bin and contains every
designated witness. -/
theorem exact_optimal_bin_class (π : P)
    (hmissing : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s) (b : B) :
    ∃ c : Fin k, D.classVertices C c ⊆ D.bin π b ∧ H.witness π b ⊆ D.classVertices C c := by
  obtain ⟨c,hc,huniq⟩ := D.unique_color_assigned_bin H C π hmissing hrep b
  refine ⟨c.val,?_,?_⟩
  · have h := D.class_subset_assigned C H c
    simpa [hc] using h
  · intro x hx
    obtain ⟨a,ha,he⟩ := D.witness_uses_own_bin H C π hsp b hx
    have hsame : a=c := huniq a he
    exact (D.mem_classVertices_iff C c.val x).mpr ⟨by simp,by rw [← hsame,ha]⟩

omit [Fintype P] [DecidableEq B] in
/-- Every represented phase special vertex has a distinct special color,
and every remaining color has such a representative if there are no
spare colors. -/
theorem every_nonbin_color_has_special (π : P)
    (hsp : (D.spareColors C H π).card=0) (c : Fin k)
    (hn : c ∉ D.representedColors C H π) :
    ∃ a : ↥(D.special π \ (∅ : Finset V) : Finset V),
      C ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩=c := by
  classical
  have hs : c ∈ D.survivingSpecialColors C π := by
    by_contra hnot
    have hc : c ∈ D.spareColors C H π :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hu =>
        (Finset.mem_union.mp hu).elim hn hnot⟩
    have hp := Finset.card_pos.mpr (show (D.spareColors C H π).Nonempty from ⟨c,hc⟩)
    omega
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hs
  exact ⟨a,ha⟩

end DoubleCritical.PhaseData
