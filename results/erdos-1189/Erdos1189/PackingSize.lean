module
public import Erdos1189.FinitePacking
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators
namespace Erdos1189

variable {ι : Type*} [DecidableEq ι]

theorem packWeight_sum {V : Finset ι} {G : Finset (Finset ι)}
    (h : PackPartition V G) (w : ι→ℝ) :
    ∑ A∈G,packWeight w A = packWeight w V := by
  unfold packWeight
  have hs : (∑ i∈G.biUnion id,w i) = ∑ A∈G,∑ i∈A,w i := Finset.sum_biUnion h.disjoint
  rw [h.cover] at hs
  exact hs.symm

omit [DecidableEq ι] in
theorem packWeight_mono (w : ι→ℝ) (hw : ∀ i,0≤w i) {V A : Finset ι} (hA : A⊆V) :
    packWeight w A≤packWeight w V := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun i _ _=>hw i)

/-- At most one of the final small blocks has weight at most B/2. -/
theorem small_pack_size {V : Finset ι} {G : Finset (Finset ι)} (h : PackPartition V G)
    (w : ι→ℝ) (hw : ∀ i,0≤w i) (B : ℝ) (hB : 0<B)
    (hpair : ∀ A∈G,∀ C∈G,A≠C→B<packWeight w A+packWeight w C) :
    (G.card:ℝ)*B ≤ 2*packWeight w V+B := by
  classical
  by_cases hG : G.Nonempty
  · have hChoice : ∃ A∈G,∀ C∈G.erase A,B/2≤packWeight w C := by
      by_cases hsmall : ∃ A∈G,packWeight w A≤B/2
      · obtain ⟨A,hA,hAs⟩ := hsmall
        refine ⟨A,hA,fun C hC=>?_⟩
        have hp := hpair A hA C (Finset.mem_erase.mp hC).2 (Ne.symm (Finset.mem_erase.mp hC).1)
        linarith
      · obtain ⟨A,hA⟩ := hG
        refine ⟨A,hA,fun C hC=>?_⟩
        by_contra hn
        exact hsmall ⟨C,(Finset.mem_erase.mp hC).2,le_of_lt (lt_of_not_ge hn)⟩
    obtain ⟨A,hA,hK⟩ := hChoice
    have hLo : ((G.erase A).card:ℝ)*(B/2) ≤ ∑ C∈G.erase A,packWeight w C := by
      simpa using (Finset.sum_le_sum (s:=G.erase A) (f:=fun _=>B/2) (g:=packWeight w) hK)
    have hUp : (∑ C∈G.erase A,packWeight w C) ≤ ∑ C∈G,packWeight w C := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro C _ _
      exact Finset.sum_nonneg fun i _=>hw i
    rw [packWeight_sum h w] at hUp
    have hc : ((G.erase A).card:ℝ)+1=(G.card:ℝ) := by
      exact_mod_cast (show (G.erase A).card+1=G.card by rw [Finset.card_erase_of_mem hA]; have := Finset.card_pos.mpr ⟨A,hA⟩; omega)
    have hLo' : ((G.card:ℝ)-1)*(B/2) ≤ packWeight w V := by
      rw [← hc,add_sub_cancel_right]
      exact hLo.trans hUp
    linarith
  · have he : G=∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    rw [he]
    have hV : 0≤packWeight w V := Finset.sum_nonneg fun i _=>hw i
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    linarith

/-- Split expensive digits off individually, and pack the cheap digits.
The combined number of available names is at most 3*mass/B+1. -/
theorem split_packing (V : Finset ι) (w : ι→ℝ) (hw : ∀ i,0≤w i) (B : ℝ) (hB : 0<B) :
    ∃ G : Finset (Finset ι), PackPartition (V.filter fun i=>w i≤B) G ∧
      (∀ A∈G,packWeight w A≤B) ∧
      (((V.filter fun i=>B<w i).card:ℝ)+(G.card:ℝ))*B ≤ 3*packWeight w V+B := by
  classical
  let X := V.filter fun i=>B<w i
  let W := V.filter fun i=>w i≤B
  obtain ⟨G,hG,hCap,hPair⟩ := small_pack_exists W w B fun i hi=>(Finset.mem_filter.mp hi).2
  have hSmall := small_pack_size hG w hw B hB hPair
  have hBig : (X.card:ℝ)*B ≤ packWeight w X := by
    simpa [packWeight] using (Finset.sum_le_sum (s:=X) (f:=fun _=>B) (g:=w)
      fun i hi=>(Finset.mem_filter.mp hi).2.le)
  have hW : packWeight w W≤packWeight w V := packWeight_mono w hw (Finset.filter_subset _ _)
  have hX : packWeight w X≤packWeight w V := packWeight_mono w hw (Finset.filter_subset _ _)
  refine ⟨G,hG,hCap,?_⟩
  change ((X.card:ℝ)+(G.card:ℝ))*B≤3*packWeight w V+B
  rw [add_mul]
  linarith

end Erdos1189
