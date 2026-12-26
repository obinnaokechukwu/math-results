module
public import SharpSparseBases.SparseFullTableConclusions

/-! # Balanced sides by actual partition and paid unions. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u

/-- Partition (or pad) targets into h classes of size at most p. -/
theorem partition_atMost {A : Type u} [DecidableEq A] (h p : ℕ) (S : Finset A)
    (hs : S.card≤h*p) :
    ∃ C : Fin h→Finset A, (∀ i,(C i).card≤p) ∧ S⊆Finset.univ.biUnion C := by
  classical
  induction h generalizing S with
  | zero =>
    have he : S=∅ := Finset.card_eq_zero.mp (by simpa using hs)
    exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,by rw [he];exact Finset.empty_subset _⟩
  | succ h ih =>
    obtain ⟨F,hF,hFc⟩ := Finset.exists_subset_card_eq (min_le_left S.card p)
    let R := S \ F
    have hR : R.card≤h*p := by
      rw [Finset.card_sdiff_of_subset hF,hFc,Nat.succ_mul] at *
      omega
    obtain ⟨D,hD,hcov⟩ := ih R hR
    refine ⟨Fin.cons F D,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [hFc]
      · simpa using hD j
    · intro a ha
      by_cases hf : a∈F
      · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,by simpa using hf⟩
      · obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_sdiff.mpr ⟨ha,hf⟩))
        exact Finset.mem_biUnion.mpr ⟨j.succ,Finset.mem_univ _,by simpa using haj⟩

/-- Pad an actual set to a prescribed cardinality inside the same finite alphabet. -/
theorem pad_to_card {A : Type u} [Fintype A] [DecidableEq A] (S : Finset A)
    (p : ℕ) (hS : S.card≤p) (hp : p≤Fintype.card A) :
    ∃ T : Finset A,S⊆T ∧ T.card=p := by
  classical
  have h : p-S.card≤((Finset.univ : Finset A) \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  obtain ⟨U,hU,hUc⟩ := Finset.exists_subset_card_eq h
  have hd : Disjoint S U := Finset.disjoint_left.mpr (fun x hx hu=>
    (Finset.mem_sdiff.mp (hU hu)).2 hx)
  exact ⟨S∪U,Finset.subset_union_left,by rw [Finset.card_union_of_disjoint hd,hUc];omega⟩

/-- Literal coverage by unions of h boxes, each having one dominant axis.
The numeric bound explicitly sums the other-side cost, so no side is charged
as free. -/
theorem balance_from_class_boxes {h : ℕ} {G : Type u} [DecidableEq G]
    (T : (Fin h→G)→G) (S : Finset G) (A : Fin h→Finset G)
    (hS : S⊆Finset.univ.biUnion A) (B : Fin h→Box (fun _ : Fin h=>G))
    (hcov : ∀ j,Covers T (B j) (A j)) (v ε : ℝ)
    (_hε : 0≤ε) (_hv : 0≤v)
    (htotal : ∀ j,(unitCost (B j):ℝ)≤(1+ε)*v)
    (hother : ∀ j,(otherCost j (B j):ℝ)≤ε*v) :
    ∃ C : Box (fun _ : Fin h=>G),Covers T C S ∧
      ∀ i,((C i).card:ℝ)≤(1+ε*(h:ℝ))*v := by
  classical
  let C (i : Fin h) := Finset.univ.biUnion (fun j=>B j i)
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨j,hj,haj⟩ := Finset.mem_biUnion.mp (hS ha)
    obtain ⟨t,ht,he⟩ := (mem_outputs T (B j) a).mp (hcov j haj)
    exact (mem_outputs T C a).mpr ⟨t,fun i=>Finset.mem_biUnion.mpr ⟨j,hj,ht i⟩,he⟩
  · intro i
    have hc : ((C i).card:ℝ)≤∑ j : Fin h,((B j i).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hi : ((B i i).card:ℝ)≤(1+ε)*v := by
      have h := htotal i
      rw [(weighted_side_split i 1 (B i)).2,Nat.cast_add] at h
      linarith [show 0≤(otherCost i (B i):ℝ) by positivity]
    have hj (j : Fin h) (hne : j≠i) : ((B j i).card:ℝ)≤ε*v := by
      have hle : (B j i).card≤otherCost j (B j) := by
        unfold otherCost
        exact Finset.single_le_sum (f:=fun i=>(B j i).card) (fun _ _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_univ _⟩)
      exact (by exact_mod_cast hle : ((B j i).card:ℝ)≤otherCost j (B j)).trans (hother j)
    calc
      _ ≤ _ := hc
      _ = (B i i).card+∑ j∈Finset.univ.erase i,((B j i).card:ℝ) := by
        rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      _ ≤ (1+ε)*v+∑ j∈Finset.univ.erase i,ε*v := add_le_add hi (Finset.sum_le_sum
        (fun j hj'=>hj j (Finset.mem_erase.mp hj').1))
      _ = _ := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        have hh : 1≤h := by have := i.isLt;omega
        rw [Nat.cast_sub hh]
        ring

end SharpSparseBases
