module

public import DoubleCritical.RequestTransversals

/-! # Obstruction failure in every foreign phase (Lemma 5.2).
A request is served by a nonempty actual color class contained in its
allowed set. Every represented class has q witnesses, and every other
class contains its phase's special representative. These two facts exclude
outside singleton requests and disjoint foreign remainders. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

def ServesLabel (L : Finset V) : Prop :=
  ∃ c : Fin k, (D.classVertices C c).Nonempty ∧ D.classVertices C c ⊆ L

omit [Fintype P] in
theorem represented_class_witnesses (π : P)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {c : Fin k} (hc : c ∈ D.representedColors C H π) :
    ∃ b : B, D.classVertices C c ⊆ D.bin π b ∧ H.witness π b ⊆ D.classVertices C c := by
  classical
  obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
  let b := (D.assignBin C H a).2
  have hphase : (D.assignBin C H a).1=π := (Finset.mem_filter.mp ha).2
  have hpair : D.assignBin C H a=(π,b) := Prod.ext hphase rfl
  refine ⟨b,?_,?_⟩
  · have hsub := D.class_subset_assigned C H a
    simpa [hac,hpair] using hsub
  · intro x hx
    obtain ⟨a',ha',hp'⟩ := D.witness_uses_own_bin H C π hsp b hx
    obtain ⟨u,_,hu⟩ := D.unique_color_assigned_bin H C π hm hrep b
    have he : a'=a := (hu a' hp').trans (hu a hpair).symm
    exact (D.mem_classVertices_iff C c x).mpr
      ⟨by simp,ha'.symm.trans ((congrArg Subtype.val he).trans hac)⟩

omit [Fintype P] [DecidableEq B] in
theorem nonrepresented_has_special (π : P) (hsp : (D.spareColors C H π).card=0)
    {c : Fin k} (hc : c ∉ D.representedColors C H π) :
    ∃ x ∈ D.special π, x ∈ D.classVertices C c := by
  obtain ⟨a,ha⟩ := D.every_nonbin_color_has_special H C π hsp c hc
  exact ⟨a.val,(Finset.mem_sdiff.mp a.property).1,
    (D.mem_classVertices_iff C c a.val).mpr ⟨(Finset.mem_sdiff.mp a.property).2,ha⟩⟩

omit [Fintype P] in
theorem outside_singleton_unserved (π : P)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {z : V} (hz : z ∉ D.special π) :
    ¬ D.ServesLabel C {z} := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c ∈ D.representedColors C H π
  · obtain ⟨b,_,hw⟩ := D.represented_class_witnesses H C π hm hsp hrep hc
    have hcard := Finset.card_le_card (hw.trans hsub)
    rw [H.witnessCard π b, Finset.card_singleton] at hcard
    have hq := H.largeParameters.2
    omega
  · obtain ⟨x,hx,hm⟩ := D.nonrepresented_has_special H C π hsp hc
    have he := Finset.mem_singleton.mp (hsub hm)
    exact hz (he ▸ hx)

omit [Fintype P] in
theorem foreign_remainder_unserved (ρ π : P) (X : Finset V)
    (hne : π ≠ ρ)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {L : Finset V} (hL : L ∈ D.remainders ρ X) (hd : Disjoint L (D.special π)) :
    ¬ D.ServesLabel C L := by
  classical
  rintro ⟨c,_,hsub⟩
  by_cases hc : c ∈ D.representedColors C H π
  · obtain ⟨b,hbin,hw⟩ := D.represented_class_witnesses H C π hm hsp hrep hc
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hL
    have hi : H.witness π b ⊆ D.bin π b ∩ D.bin ρ a := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨hbin (hw hx),?_⟩
      have he := hsub (hw hx)
      rw [← ha] at he
      exact (Finset.mem_sdiff.mp he).1
    have hcard := (Finset.card_le_card hi).trans (H.crossBinIntersection π ρ b a hne)
    rw [H.witnessCard π b] at hcard
    have hq := H.largeParameters.2
    omega
  · obtain ⟨x,hx,hm⟩ := D.nonrepresented_has_special H C π hsp hc
    exact Finset.disjoint_left.mp hd (hsub hm) hx

omit [Fintype P] in
/-- Every member of the other-phase obstruction fails in an optimum
represented by π. -/
theorem other_obstruction_unserved (ρ π : P) (X : Finset V)
    (hne : π ≠ ρ)
    (hm : (D.missingNames C H π).card=0)
    (hsp : (D.spareColors C H π).card=0)
    (hrep : (D.representedColors C H π).card=s)
    {L : Finset V} (hL : L ∈ D.otherObstruction ρ X π) :
    ¬D.ServesLabel C L := by
  classical
  rcases Finset.mem_union.mp hL with h | h
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    exact D.outside_singleton_unserved H C π hm hsp hrep (Finset.mem_sdiff.mp hz).2
  · exact D.foreign_remainder_unserved H C ρ π X hne hm hsp hrep
      (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2

end DoubleCritical.PhaseData
