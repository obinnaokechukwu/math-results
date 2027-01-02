module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open scoped BigOperators
namespace Erdos1189

variable {ι : Type*} [DecidableEq ι]

def packWeight (w : ι→ℝ) (A : Finset ι) : ℝ := ∑ i∈A,w i

structure PackPartition (V : Finset ι) (G : Finset (Finset ι)) : Prop where
  nonempty : ∀ A∈G,A.Nonempty
  subset : ∀ A∈G,A⊆V
  cover : G.biUnion id=V
  disjoint : (↑G : Set (Finset ι)).PairwiseDisjoint id

theorem singleton_partition (V : Finset ι) : PackPartition V (V.image fun i=>({i}:Finset ι)) := by
  classical
  constructor
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.singleton_nonempty _
  · intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.singleton_subset_iff.mpr hi
  · ext i
    simp only [Finset.mem_biUnion,Finset.mem_image,id_eq]
    constructor
    · rintro ⟨A,⟨j,hj,rfl⟩,hi⟩
      exact Finset.mem_singleton.mp hi ▸ hj
    · intro hi
      exact ⟨{i},⟨i,hi,rfl⟩,Finset.mem_singleton_self _⟩
  · intro A hA B hB hne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_left.mpr fun i hi hj=>hne (by rw [← Finset.mem_singleton.mp hi,← Finset.mem_singleton.mp hj])

/-- Combining two disjoint blocks of a partition preserves its exact roster. -/
theorem merge_partition (V : Finset ι) (G : Finset (Finset ι)) (h : PackPartition V G)
    (A B : Finset ι) (hA : A∈G) (hB : B∈G) (hne : A≠B) :
    PackPartition V (insert (A∪B) ((G.erase A).erase B)) ∧
      (insert (A∪B) ((G.erase A).erase B)).card<G.card := by
  classical
  let K := (G.erase A).erase B
  let H := insert (A∪B) K
  have hK (C : Finset ι) (hc : C∈K) : C∈G ∧ C≠A ∧ C≠B := by
    simpa [K,Finset.mem_erase,and_assoc,and_left_comm,and_comm] using hc
  have hAB : A∪B∉K := by
    intro hAB
    obtain ⟨hg,hna,_⟩ := hK _ hAB
    obtain ⟨i,hi⟩ := h.nonempty A hA
    exact Finset.disjoint_left.mp (h.disjoint hg hA hna) (Finset.mem_union_left _ hi) hi
  refine ⟨?_,?_⟩
  · constructor
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · obtain ⟨i,hi⟩ := h.nonempty A hA
        exact ⟨i,Finset.mem_union_left _ hi⟩
      · exact h.nonempty _ (hK _ hc).1
    · intro C hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact Finset.union_subset (h.subset A hA) (h.subset B hB)
      · exact h.subset _ (hK _ hc).1
    · ext i
      constructor
      · intro hi
        obtain ⟨C,hC,hiC⟩ := Finset.mem_biUnion.mp hi
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact (Finset.union_subset (h.subset A hA) (h.subset B hB)) hiC
        · exact h.subset _ (hK _ hC).1 hiC
      · intro hi
        have hi' : i∈G.biUnion id := h.cover.symm ▸ hi
        obtain ⟨C,hC,hiC⟩ := Finset.mem_biUnion.mp hi'
        by_cases hCA : C=A
        · subst C
          exact Finset.mem_biUnion.mpr ⟨A∪B,Finset.mem_insert_self _ _,Finset.mem_union_left _ hiC⟩
        · by_cases hCB : C=B
          · subst C
            exact Finset.mem_biUnion.mpr ⟨A∪B,Finset.mem_insert_self _ _,Finset.mem_union_right _ hiC⟩
          · exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCB,Finset.mem_erase.mpr ⟨hCA,hC⟩⟩),hiC⟩
    · intro C hC D hD hCD
      rcases Finset.mem_insert.mp hC with rfl | hC
      · rcases Finset.mem_insert.mp hD with rfl | hD
        · exact (hCD rfl).elim
        · obtain ⟨hg,hna,hnb⟩ := hK _ hD
          exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_union.mp hi).elim
            (fun ha => Finset.disjoint_left.mp (h.disjoint hg hA hna) hj ha)
            (fun hb => Finset.disjoint_left.mp (h.disjoint hg hB hnb) hj hb)
      · rcases Finset.mem_insert.mp hD with rfl | hD
        · obtain ⟨hg,hna,hnb⟩ := hK _ hC
          exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_union.mp hj).elim
            (fun ha => Finset.disjoint_left.mp (h.disjoint hg hA hna) hi ha)
            (fun hb => Finset.disjoint_left.mp (h.disjoint hg hB hnb) hi hb)
        · exact h.disjoint (hK _ hC).1 (hK _ hD).1 hCD
  · change H.card<G.card
    have hBA : B∈G.erase A := Finset.mem_erase.mpr ⟨Ne.symm hne,hB⟩
    have hpos : 2≤G.card := by
      have := Finset.card_pos.mpr ⟨B,hBA⟩
      rw [Finset.card_erase_of_mem hA] at this
      omega
    rw [Finset.card_insert_of_notMem hAB]
    change ((G.erase A).erase B).card+1<G.card
    rw [Finset.card_erase_of_mem hBA,Finset.card_erase_of_mem hA]
    omega

/-- Small blocks can be packed until no two can be joined within the cap.
This is the finite packing argument, using a minimal feasible partition. -/
theorem small_pack_exists (V : Finset ι) (w : ι→ℝ) (B : ℝ)
    (hsmall : ∀ i∈V,w i≤B) :
    ∃ G : Finset (Finset ι), PackPartition V G ∧ (∀ A∈G,packWeight w A≤B) ∧
      ∀ A∈G,∀ C∈G,A≠C→B<packWeight w A+packWeight w C := by
  classical
  let feasible (n : ℕ) : Prop := ∃ G : Finset (Finset ι), G.card=n ∧ PackPartition V G ∧ ∀ A∈G,packWeight w A≤B
  have hex : ∃ n,feasible n := by
    let G:=V.image fun i=>({i}:Finset ι)
    refine ⟨G.card,G,rfl,singleton_partition V,?_⟩
    intro A hA
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hA
    simpa [packWeight] using hsmall i hi
  obtain ⟨G,hG,hPart,hCap⟩ := Nat.find_spec hex
  refine ⟨G,hPart,hCap,?_⟩
  intro A hA C hC hne
  by_contra hbad
  have hsum : packWeight w A+packWeight w C≤B := le_of_not_gt hbad
  let H:=insert (A∪C) ((G.erase A).erase C)
  obtain ⟨hH,hLt⟩ := merge_partition V G hPart A C hA hC hne
  have hHC : ∀ X∈H,packWeight w X≤B := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · unfold packWeight at *
      have hd : Disjoint A C := hPart.disjoint hA hC hne
      rw [Finset.sum_union hd]
      exact hsum
    · exact hCap _ (Finset.mem_erase.mp (Finset.mem_erase.mp hX).2).2
  have hmin := Nat.find_min' hex (show feasible H.card from ⟨H,rfl,hH,hHC⟩)
  change H.card<G.card at hLt
  omega

end Erdos1189
