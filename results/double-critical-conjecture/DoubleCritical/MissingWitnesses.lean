module

public import DoubleCritical.RepresentedClasses

/-! # Missing-bin witnesses (§6.1).
Each witness of a missing bin that survives both the marked exception and
vertex deletion must have a spare color. Different missing bins have
disjoint witness sets. The exact lower count is (q-1-h)*u. -/

@[expose] public section

open scoped BigOperators
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {X : Finset V} {k p s q h : ℕ}
variable (C : (deleteVertices D.graph (X : Set V)).Coloring (Fin k))
variable (H : D.Conditions p s q h) (π : P)

omit [Fintype P] in
noncomputable def presentNames : Finset B :=
  (D.representedBins C H π).image Prod.snd

omit [Fintype P] in
noncomputable def missingNames : Finset B := Finset.univ \ D.presentNames C H π

omit [Fintype P] in
theorem presentNames_card :
    (D.presentNames C H π).card = (D.representedBins C H π).card := by
  classical
  unfold presentNames
  apply Finset.card_image_iff.mpr
  intro a ha b hb he
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he

omit [Fintype P] in
theorem missingNames_card_add :
    (D.missingNames C H π).card + (D.representedBins C H π).card = s := by
  have ha := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (D.presentNames C H π))
  change (D.missingNames C H π).card + _ = _ at ha
  simpa [D.presentNames_card C H π,H.binCount] using ha

omit [Fintype P] [DecidableEq B] in
def survivingWitnesses (b : B) : Finset V := (H.witness π b \ D.marks) \ X

omit [Fintype P] [DecidableEq B] in
theorem survivingWitnesses_card_ge (hX : X.card ≤ h) (b : B) :
    q-1-h ≤ (D.survivingWitnesses (X:=X) H π b).card := by
  have hc : (D.marks ∩ H.witness π b).card ≤ 1 := by
    rw [Finset.inter_comm]
    exact (Finset.card_le_card (fun x hx =>
      Finset.mem_inter.mpr ⟨H.witnessSubset π b (Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hx).2⟩)).trans
      (D.bin_marked_card_le_one π b)
  have h₁ := Finset.card_sdiff (s:=D.marks) (t:=H.witness π b)
  rw [H.witnessCard π b] at h₁
  have h₂ := Finset.card_le_card_sdiff_add_card (s:=H.witness π b \ D.marks) (t:=X)
  change q-1-h ≤ ((H.witness π b \ D.marks) \ X).card
  omega

omit [Fintype P] in
theorem survivingWitnesses_pairwise :
    (D.missingNames C H π : Set B).PairwiseDisjoint (D.survivingWitnesses (X:=X) H π) := by
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hxb : x ∈ D.bin π b := H.witnessSubset π b (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hxc : x ∈ D.bin π c := H.witnessSubset π c (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
  exact Finset.disjoint_left.mp (D.binsDisjoint π b c hbc) hxb hxc

omit [Fintype P] in
noncomputable def allMissingWitnesses : Finset V :=
  (D.missingNames C H π).biUnion (D.survivingWitnesses (X:=X) H π)

omit [Fintype P] in
theorem allMissingWitnesses_card_ge (hX : X.card ≤ h) :
    (q-1-h)*(D.missingNames C H π).card ≤ (D.allMissingWitnesses C H π).card := by
  classical
  rw [allMissingWitnesses,Finset.card_biUnion (D.survivingWitnesses_pairwise C H π)]
  calc
    _ = ∑ b ∈ D.missingNames C H π, (q-1-h) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun b _ => D.survivingWitnesses_card_ge H π hX b)

omit [Fintype P] in
/-- An unmarked surviving witness of a missing bin cannot use a surviving
special color (it is adjacent to its special representative), nor can it
belong to a represented bin color of the same phase. -/
theorem missing_witness_spare (b : B) (hb : b ∈ D.missingNames C H π)
    {x : V} (hx : x ∈ D.survivingWitnesses (X:=X) H π b) :
    C ⟨x,(Finset.mem_sdiff.mp hx).2⟩ ∈ D.spareColors C H π := by
  classical
  let v : ((X : Set V)ᶜ : Set V) := ⟨x,(Finset.mem_sdiff.mp hx).2⟩
  have hw : x ∈ H.witness π b := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have hbin : x ∈ D.bin π b := H.witnessSubset π b hw
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hm
  rcases Finset.mem_union.mp hm with hrep | hspecial
  · obtain ⟨c,hc,hce⟩ := Finset.mem_image.mp hrep
    have hphase : (D.assignBin C H c).1 = π := (Finset.mem_filter.mp hc).2
    have hmem : x ∈ D.classVertices C c.val :=
      (D.mem_classVertices_iff C c.val x).mpr ⟨v.property,hce.symm⟩
    have hbin' := D.class_subset_assigned C H c hmem
    rw [hphase] at hbin'
    have he : b = (D.assignBin C H c).2 := by
      by_contra hn
      exact Finset.disjoint_left.mp (D.binsDisjoint π b _ hn) hbin hbin'
    have ha : D.assignBin C H c ∈ D.assignedBins C H :=
      Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
    have ha' : D.assignBin C H c ∈ D.representedBins C H π :=
      Finset.mem_filter.mpr ⟨ha,hphase⟩
    have hpres : b ∈ D.presentNames C H π := Finset.mem_image.mpr ⟨_,ha',he.symm⟩
    exact (Finset.mem_sdiff.mp hb).2 hpres
  · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hspecial
    exact C.valid (show (deleteVertices D.graph (X : Set V)).Adj v
      ⟨a.val,(Finset.mem_sdiff.mp a.property).2⟩ from
      H.witnessSpecial π b x a.val hw (Finset.mem_sdiff.mp a.property).1) ha.symm

end DoubleCritical.PhaseData
