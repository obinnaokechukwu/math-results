module

public import DoubleCritical.MissingContradiction
public import DoubleCritical.DeletionJoin
public import Mathlib.Data.Finset.Lattice.Fold

/-! # Exact chromatic losses from the three deterministic conditions (§6.1).
The existence of these conditions remains the later probabilistic proof.
Here no additional graph assumptions are introduced: the displayed upper
bound, class counts and missing-bin contradiction yield the exact lower
bound for every small deletion set. -/

@[expose] public section

namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (D : PhaseData V P B K) {p s q h : ℕ}

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem recognitionCount_ge (X : Finset V) (π : P) :
    (X ∩ D.special π).card ≤ D.recognitionCount X := by
  unfold recognitionCount
  exact Finset.le_sup (f := fun ρ : P => (X ∩ D.special ρ).card) (Finset.mem_univ π)

omit [DecidableEq B] in
theorem recognitionCount_le (H : D.Conditions p s q h) (X : Finset V) : D.recognitionCount X ≤ p := by
  unfold recognitionCount
  apply Finset.sup_le
  intro π _
  exact (Finset.card_le_card Finset.inter_subset_right).trans (by rw [H.specialCard])

omit [Fintype P] [DecidableEq B] in
theorem displayedDeletionCard (H : D.Conditions p s q h) (π : P) (X : Finset V) :
    (D.special π \ X).card = p - (X ∩ D.special π).card := by
  rw [Finset.card_sdiff,H.specialCard]

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem exists_max_phase [Nonempty P] (X : Finset V) :
    ∃ π : P, D.recognitionCount X = (X ∩ D.special π).card := by
  classical
  obtain ⟨π,_,he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P)
    Finset.univ_nonempty (fun π => (X ∩ D.special π).card)
  exact ⟨π,he⟩

omit [DecidableEq B] in
theorem deletion_chi_upper (H : D.Conditions p s q h) [Nonempty P] (X : Finset V) :
    chi (deleteVertices D.graph (X : Set V)) ≤ p+s-D.recognitionCount X := by
  obtain ⟨π,hπ⟩ := D.exists_max_phase X
  have hc := D.deletion_chi_le_displayed π X
  rw [D.displayedDeletionCard H π X,H.binCount,← hπ] at hc
  have hr := D.recognitionCount_le H X
  omega

/-- The central deterministic conclusion of §6.1: no deletion loses more
colors than its maximum special intersection. -/
theorem deletion_chi_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) (X : Finset V) (hX : X.card ≤ h) :
    chi (deleteVertices D.graph (X : Set V)) = p+s-D.recognitionCount X := by
  classical
  let k := chi (deleteVertices D.graph (X : Set V))
  obtain ⟨C⟩ := colorable_chi (deleteVertices D.graph (X : Set V))
  have hk : k ≤ p+s-D.recognitionCount X := D.deletion_chi_upper H X
  have hk10 : k ≤ 10*p := by omega
  obtain ⟨π,hπ⟩ := D.represented_phase C H hk10 hX
  let r := D.recognitionCount X
  let u := (D.missingNames C H π).card
  let represented := (D.representedColors C H π).card
  let special := (D.survivingSpecialColors C π).card
  let spare := (D.spareColors C H π).card
  have hr : r ≤ p := D.recognitionCount_le H X
  have huadd : u + (D.representedBins C H π).card = s := D.missingNames_card_add C H π
  have hu : u ≤ s := by omega
  have hrep : s-u ≤ represented := by
    have he : (D.representedBins C H π).card ≤ represented :=
      D.representedBins_card_le_colors C H π
    omega
  have hfrac : 4*u ≤ p := by
    change 4*(D.representedBins C H π).card+p>4*s at hπ
    omega
  have hspecial : p-r ≤ special := by
    rw [show special = (D.survivingSpecialColors C π).card from rfl,
      D.survivingSpecialColors_card C π,D.displayedDeletionCard H π X]
    exact Nat.sub_le_sub_left (D.recognitionCount_ge X π) _
  have hparts : spare+represented+special = k := D.spareColors_card_add C H π
  have hspare : spare ≤ u :=
    ClassArithmetic.spare_class_count p s r u represented special spare k
      hr hu hrep hspecial (by omega) hk
  have hu0 : u=0 := D.missing_zero_of_spare_bound C H π hX hfrac hspare
  exact ClassArithmetic.exact_total_at_no_missing p s r represented special k hr
    (by omega) hspecial (by omega) hk

omit [Fintype V] [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem recognitionCount_empty : D.recognitionCount (∅ : Finset V) = 0 := by
  simp [recognitionCount]

theorem chi_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) : chi D.graph = p+s := by
  have he : ((∅ : Finset V) : Set V) = (∅ : Set V) := Finset.coe_empty
  have hc : chi (deleteVertices D.graph ((∅ : Finset V) : Set V)) =
      chi (deleteVertices D.graph (∅ : Set V)) :=
    congrArg (fun X : Set V => chi (deleteVertices D.graph X)) he
  calc
    chi D.graph = chi (deleteVertices D.graph (∅ : Set V)) :=
      (chi_delete_empty D.graph).symm
    _ = chi (deleteVertices D.graph ((∅ : Finset V) : Set V)) := hc.symm
    _ = p+s-D.recognitionCount (∅ : Finset V) := D.deletion_chi_exact H hs ∅ (by simp)
    _ = p+s := by rw [D.recognitionCount_empty,Nat.sub_zero]

theorem loss_exact (H : D.Conditions p s q h) [Nonempty P] (hs : s = 9*p) (X : Finset V) (hX : X.card ≤ h) :
    loss D.graph (X : Set V) = D.recognitionCount X := by
  rw [loss,D.chi_exact H hs,D.deletion_chi_exact H hs X hX]
  have hr := D.recognitionCount_le H X
  omega

end DoubleCritical.PhaseData
