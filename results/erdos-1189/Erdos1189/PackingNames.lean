module
public import Erdos1189.PackingSize
public import Mathlib.Data.Finset.Sum
import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators
namespace Erdos1189

variable {ι : Type*} [DecidableEq ι]

noncomputable def packNames (X : Finset ι) (G : Finset (Finset ι)) (T : Finset ι) : Finset (ι⊕Finset ι) :=
  (T∩X).disjSum (G.filter fun A=>(A∩T).Nonempty)

def selectedCheap (N : Finset (ι⊕Finset ι)) : Finset ι := N.toRight.biUnion id

/-- The trace has a name for each expensive digit used and each cheap block
met. These names are at most as numerous as the trace itself. The cheap
union is paid for at the cap per named block. -/
theorem packing_names_spec (V : Finset ι) (w : ι→ℝ) (B : ℝ) (hB : 0≤B)
    (G : Finset (Finset ι)) (hG : PackPartition (V.filter fun i=>w i≤B) G)
    (hCap : ∀ A∈G,packWeight w A≤B) (T : Finset ι) (hT : T⊆V) (L : ℕ) (hL : T.card≤L) :
    let X := V.filter fun i=>B<w i
    let N := packNames X G T
    N⊆X.disjSum G ∧ N.card≤L ∧ N.toLeft=T∩X ∧
      T⊆N.toLeft∪selectedCheap N ∧ selectedCheap N⊆V ∧
      packWeight w (selectedCheap N)≤(L:ℝ)*B := by
  classical
  let X := V.filter fun i=>B<w i
  let K := G.filter fun A=>(A∩T).Nonempty
  let N := packNames X G T
  have hNK : N=(T∩X).disjSum K := rfl
  have hLeft : N.toLeft=T∩X := by simp [hNK]
  have hRight : N.toRight=K := by simp [hNK]
  have hK : K⊆G := Finset.filter_subset _ _
  have hF : ∀ A : K, ∃ x : ↥(T\X), x.val∈A.val := by
    intro A
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp A.property).2
    obtain ⟨hxA,hxT⟩ := Finset.mem_inter.mp hx
    have hxW := Finset.mem_filter.mp (hG.subset A.val (hK A.property) hxA)
    have hxX : x∉X := fun h=>not_lt_of_ge hxW.2 (Finset.mem_filter.mp h).2
    exact ⟨⟨x,Finset.mem_sdiff.mpr ⟨hxT,hxX⟩⟩,hxA⟩
  choose f hf using hF
  have hfi : Function.Injective f := by
    intro A C he
    apply Subtype.ext
    by_contra hn
    have h1 := hf A
    have h2 := hf C
    rw [he] at h1
    exact Finset.disjoint_left.mp (hG.disjoint (hK A.property) (hK C.property) hn) h1 h2
  have hKcard := Finset.card_le_card_of_injective hfi
  have hComplement : (T\X).card=T.card-(T∩X).card := by
    rw [← Finset.sdiff_inter_self_left T X,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  have hCard : N.card≤L := by
    rw [hNK,Finset.card_disjSum]
    rw [hComplement] at hKcard
    have hsub := Finset.card_le_card (Finset.inter_subset_left : T∩X⊆T)
    omega
  have hSel : selectedCheap N=K.biUnion id := by simp [selectedCheap,hRight]
  refine ⟨?_,hCard,hLeft,?_,?_,?_⟩
  · change N⊆X.disjSum G
    rw [hNK]
    exact Finset.disjSum_mono Finset.inter_subset_right hK
  · intro i hi
    rw [hLeft,hSel]
    by_cases hiX : i∈X
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hi,hiX⟩)
    · have hiW : i∈V.filter fun i=>w i≤B := Finset.mem_filter.mpr
        ⟨hT hi,le_of_not_gt (fun h=>hiX (Finset.mem_filter.mpr ⟨hT hi,h⟩))⟩
      rw [← hG.cover] at hiW
      obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hiW
      have hAK : A∈K := Finset.mem_filter.mpr ⟨hA,⟨i,Finset.mem_inter.mpr ⟨hiA,hi⟩⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A,hAK,hiA⟩)
  · rw [hSel]
    intro i hi
    obtain ⟨A,hA,hiA⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hG.subset A (hK hA) hiA)).1
  · rw [hSel]
    have hd : (↑K : Set (Finset ι)).PairwiseDisjoint id := fun _ ha _ hb hne=>hG.disjoint (hK ha) (hK hb) hne
    have hs : packWeight w (K.biUnion id) = ∑ A∈K,packWeight w A := by
      exact Finset.sum_biUnion hd
    rw [hs]
    have hsum : (∑ A∈K,packWeight w A)≤(K.card:ℝ)*B := by
      simpa using (Finset.sum_le_sum (s:=K) (f:=packWeight w) (g:=fun _=>B) fun A hA=>hCap A (hK hA))
    have hKle : K.card≤L := by
      rw [hNK,Finset.card_disjSum] at hCard
      omega
    exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKle) hB)

end Erdos1189
