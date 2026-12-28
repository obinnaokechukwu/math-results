module

public import DoubleCritical.DeterministicLoss

/-! # Optimal phase structure, manuscript Lemma 5.1(3).
The exact loss argument on the empty deletion establishes a represented
phase with no missing bins and no spare colors. Every witness has its own
bin's represented color; special colors contain the corresponding distinct
special vertices. Uniqueness of the represented color follows from the
equal finite cardinalities of represented colors and bin names. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

variable {k : ℕ}
variable (C : (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k))

omit [Fintype P] in
theorem optimal_phase_no_spare (hs : s=9*p) (hk : k=p+s) :
    ∃ π : P, (D.missingNames C H π).card=0 ∧ (D.spareColors C H π).card=0 ∧
      (D.representedColors C H π).card=s ∧ (D.survivingSpecialColors C π).card=p := by
  classical
  have hk10 : k ≤ 10*p := by omega
  obtain ⟨π,hπ⟩ := D.represented_phase C H hk10 (by simp)
  let u := (D.missingNames C H π).card
  let represented := (D.representedColors C H π).card
  let special := (D.survivingSpecialColors C π).card
  let spare := (D.spareColors C H π).card
  have hU : u+(D.representedBins C H π).card=s := D.missingNames_card_add C H π
  have hrep : s-u≤represented := by
    have he : (D.representedBins C H π).card ≤ represented :=
      D.representedBins_card_le_colors C H π
    omega
  have hfrac : 4*u ≤ p := by
    change 4*(D.representedBins C H π).card+p>4*s at hπ
    omega
  have hspecial : special=p := by
    rw [show special=(D.survivingSpecialColors C π).card from rfl,
      D.survivingSpecialColors_card C π]
    simp [H.specialCard]
  have hparts : spare+represented+special=k := D.spareColors_card_add C H π
  have hspare : spare≤u := by omega
  have hu0 : u=0 := D.missing_zero_of_spare_bound C H π (by simp) hfrac hspare
  exact ⟨π,hu0,by omega,by omega,hspecial⟩

omit [Fintype P] [DecidableEq B] in
/-- Membership in a represented bin's ordinary class is witnessed by its
actual color, not by a hypothetical relabeling of the bin. -/
theorem witness_uses_own_bin (π : P)
    (hsp : (D.spareColors C H π).card=0)
    (b : B) {x : V} (hw : x ∈ H.witness π b) :
    ∃ c : D.LargeColors C, c.val=C ⟨x,by simp⟩ ∧
      D.assignBin C H c=(π,b) := by
  classical
  let v : (((∅ : Finset V) : Set V)ᶜ : Set V) := ⟨x,by simp⟩
  let d := C v
  have hnos : d ∉ D.spareColors C H π := by
    intro hd
    have hp := Finset.card_pos.mpr (show (D.spareColors C H π).Nonempty from ⟨d,hd⟩)
    omega
  have hcol : d ∈ D.representedColors C H π ∪ D.survivingSpecialColors C π := by
    by_contra hn
    exact hnos (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  rcases Finset.mem_union.mp hcol with hrep | hspecial
  · obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hrep
    have hphase : (D.assignBin C H c).1=π := (Finset.mem_filter.mp hc).2
    have hmem : x ∈ D.classVertices C c.val := (D.mem_classVertices_iff C c.val x).mpr ⟨v.property,hce.symm⟩
    have hbin := D.class_subset_assigned C H c hmem
    rw [hphase] at hbin
    have hb : (D.assignBin C H c).2=b := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint π _ b hn) hbin (H.witnessSubset π b hw)
    exact ⟨c,hce,Prod.ext hphase hb⟩
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hspecial
    exact (C.valid
      (show (deleteVertices D.graph ((∅ : Finset V) : Set V)).Adj v
        ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ from
        H.witnessSpecial π b x a.val hw (Finset.mem_sdiff.mp a.property).1) ha.symm).elim

end DoubleCritical.PhaseData
