module

public import DoubleCritical.ObstructionFailure

/-! # Target-phase obstruction (Lemma 5.2).
If an optimum of the maximizing phase served all target requests, each
ordinary vertex of X would be forced out of its bin and out of every
surviving special's class. Thus the induced graph on X would use only the
special colors of X, contradicting its deficient loss assumption. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)
variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))
variable (ρ : P) (X : Finset V)

def colorOn (x : V) : Fin k := C ⟨x,by simp⟩

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem class_emptyDeletion_iff (x : V) (c : Fin k) :
    x ∈ D.classVertices C c ↔ D.colorOn C x=c := by
  rw [D.mem_classVertices_iff C c x]
  constructor
  · rintro ⟨_,he⟩
    exact he
  · intro he
    exact ⟨by simp,he⟩

omit [Fintype V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem not_adj_same_color {x y : V} (h : D.colorOn C x=D.colorOn C y) :
    ¬D.graph.Adj x y :=
  fun ha => C.valid (show (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj
    ⟨x,by simp⟩ ⟨y,by simp⟩ from ha) h

omit [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem serves_singleton_forces_own_class {z : V} (hs : D.ServesLabel C {z}) :
    D.classVertices C (D.colorOn C z) ⊆ {z} := by
  obtain ⟨c,⟨v,hv⟩,hsub⟩ := hs
  have he : v=z := Finset.mem_singleton.mp (hsub hv)
  subst v
  rw [(D.class_emptyDeletion_iff C z c).mp hv]
  exact hsub

omit [Fintype P] in
/-- If the remainder of a bin is served, its serving color is the unique
represented color of that bin in the target phase. -/
theorem served_remainder_color_assigned (b : B)
    (_hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (_hrep : (D.representedColors C H ρ).card=s)
    (hs : D.ServesLabel C (D.bin ρ b \ X)) :
    ∃ a : D.LargeColors C, D.assignBin C H a=(ρ,b) ∧
      D.classVertices C a.val ⊆ D.bin ρ b \ X := by
  classical
  obtain ⟨c,⟨v,hv⟩,hsub⟩ := hs
  by_cases hc : c ∈ D.representedColors C H ρ
  · obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hc
    have hphase : (D.assignBin C H a).1=ρ := (Finset.mem_filter.mp ha).2
    have hv' : v ∈ D.classVertices C a.val := hac.symm ▸ hv
    have hbin := D.class_subset_assigned C H a hv'
    rw [hphase] at hbin
    have hb : (D.assignBin C H a).2=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint ρ _ b hn) hbin (Finset.mem_sdiff.mp (hsub hv)).1
    exact ⟨a,Prod.ext hphase hb,by simpa [hac] using hsub⟩
  · obtain ⟨w,hw,hwc⟩ := D.nonrepresented_has_special H C ρ hsp hc
    exact (Finset.disjoint_left.mp (D.specialBinDisjoint ρ b) hw (Finset.mem_sdiff.mp (hsub hwc)).1).elim

omit [Fintype P] in
/-- Each ordinary target vertex is forced out of every represented bin
class, because its own relevant bin remainder was served. -/
theorem ordinary_target_not_bin_color (y : V) (hy : y ∈ D.ordinaryTarget ρ X)
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L) :
    D.colorOn C y ∉ D.representedColors C H ρ := by
  classical
  intro hcol
  obtain ⟨a,ha,hac⟩ := Finset.mem_image.mp hcol
  have hphase : (D.assignBin C H a).1=ρ := (Finset.mem_filter.mp ha).2
  let b := (D.assignBin C H a).2
  have hpair : D.assignBin C H a=(ρ,b) := Prod.ext hphase rfl
  have hymem : y ∈ D.classVertices C a.val := (D.class_emptyDeletion_iff C y a.val).mpr hac.symm
  have hyb : y ∈ D.bin ρ b := by
    have h := D.class_subset_assigned C H a hymem
    simpa [hpair] using h
  have hrel : b ∈ D.relevantBins ρ X := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,⟨y,Finset.mem_inter.mpr ⟨hyb,hy⟩⟩⟩
  have hrem : D.bin ρ b \ X ∈ D.targetRequests ρ X :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,hrel,rfl⟩)
  obtain ⟨c,hc,hsub⟩ := D.served_remainder_color_assigned H C ρ X b hm hsp hrep (hall _ hrem)
  obtain ⟨u,_,hu⟩ := D.unique_color_assigned_bin H C ρ hm hrep b
  have he : a=c := (hu a hpair).trans (hu c hc).symm
  have hyrem : y ∈ D.bin ρ b \ X := hsub (he ▸ hymem)
  exact (Finset.mem_sdiff.mp hyrem).2 (Finset.mem_sdiff.mp hy).1

omit [Fintype P] in
/-- Every vertex in X has a same-colored representative in its special
intersection if all target requests are served. -/
theorem target_representative_in_X (y : V) (hy : y ∈ X)
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L) :
    ∃ a ∈ X ∩ D.special ρ, D.colorOn C y=D.colorOn C a := by
  classical
  by_cases hys : y ∈ D.special ρ
  · exact ⟨y,Finset.mem_inter.mpr ⟨hy,hys⟩,rfl⟩
  · have hyY : y ∈ D.ordinaryTarget ρ X := Finset.mem_sdiff.mpr ⟨hy,hys⟩
    have hno := D.ordinary_target_not_bin_color H C ρ X y hyY hm hsp hrep hall
    obtain ⟨a,has,hac⟩ := D.nonrepresented_has_special H C ρ hsp hno
    have hsame : D.colorOn C y=D.colorOn C a := ((D.class_emptyDeletion_iff C a _).mp hac).symm
    have haX : a ∈ X := by
      by_contra hn
      have hbad : a ∈ D.badSpecials ρ X := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨has,hn⟩,⟨y,hyY,D.not_adj_same_color C hsame.symm⟩⟩
      have hreq : ({a}:Finset V) ∈ D.targetRequests ρ X :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,hbad,rfl⟩)
      have hsub := D.serves_singleton_forces_own_class C (hall _ hreq)
      have hymem := (D.class_emptyDeletion_iff C y (D.colorOn C a)).mpr hsame
      exact hys (Finset.mem_singleton.mp (hsub hymem) ▸ has)
    exact ⟨a,Finset.mem_inter.mpr ⟨haX,has⟩,hsame⟩

omit [Fintype P] in
theorem target_phase_some_request_fails
    (hm : (D.missingNames C H ρ).card=0)
    (hsp : (D.spareColors C H ρ).card=0)
    (hrep : (D.representedColors C H ρ).card=s)
    (hdef : chi (D.graph.induce (X : Set V)) > (X ∩ D.special ρ).card) :
    ∃ L ∈ D.targetRequests ρ X, ¬D.ServesLabel C L := by
  classical
  by_contra hn
  have hall : ∀ L ∈ D.targetRequests ρ X, D.ServesLabel C L := by
    intro L hL
    by_contra hno
    exact hn ⟨L,hL,hno⟩
  let A := (X ∩ D.special ρ).image (D.colorOn C)
  let E : (D.graph.induce (X : Set V)).Coloring A := SimpleGraph.Coloring.mk
    (fun y => ⟨D.colorOn C y.val,by
      obtain ⟨a,ha,he⟩ := D.target_representative_in_X H C ρ X y.val y.property hm hsp hrep hall
      exact Finset.mem_image.mpr ⟨a,ha,he.symm⟩⟩)
    (fun hadj he => D.not_adj_same_color C (congrArg Subtype.val he) hadj)
  have hupper : chi (D.graph.induce (X : Set V)) ≤ A.card := by
    simpa using chi_le_of_coloring (D.graph.induce (X : Set V)) E
  exact (Nat.not_lt_of_ge (hupper.trans Finset.card_image_le)) hdef

end DoubleCritical.PhaseData
