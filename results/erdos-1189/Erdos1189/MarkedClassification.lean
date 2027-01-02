module
public import Erdos1189.MarkedEquality
public import Erdos1189.MarkedTerminal
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Heights after the lowest p-1 unmarked mixed rows; these are precisely
the b_p,...,b_s in the manuscript's increasing enumeration. -/
def omittedHeights (p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun j => p-1 ≤ (B.filter fun h=>h<j).card

theorem omittedHeights_empty (p : ℕ) (B : Finset ℕ) (hc : B.card=p-1) :
    omittedHeights p B=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hjB,hRank⟩:=Finset.mem_filter.mp hj
  have hs : (B.filter fun h=>h<j) ⊂ B := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hj' : j∈B.filter (fun h=>h<j) := he.symm ▸ hjB
    exact (Nat.lt_irrefl j) (Finset.mem_filter.mp hj').2
  have hlt := Finset.card_lt_card hs
  omega

theorem omittedHeights_erase_top (p a : ℕ) (B : Finset ℕ) (hB : ∀ j∈B,j≤a+1) :
    omittedHeights p (B.erase (a+1)) = (omittedHeights p B).erase (a+1) := by
  classical
  ext j
  simp only [omittedHeights,Finset.mem_filter,Finset.mem_erase]
  by_cases h : j=a+1
  · simp [h]
  by_cases hj : j∈B
  · have hjle := hB j hj
    have hEq : ((B.erase (a+1)).filter fun k=>k<j) = B.filter (fun k=>k<j) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_erase]
      exact ⟨fun ⟨⟨_,hk⟩,hlt⟩=>⟨hk,hlt⟩,fun ⟨hk,hlt⟩=>⟨⟨by omega,hk⟩,hlt⟩⟩
    simp [h,hj,hEq]
  · simp [h,hj]

theorem omittedHeights_top (p a : ℕ) (B : Finset ℕ)
    (hB : ∀ j∈B,j≤a+1) (hmore : p-1<B.card) :
    a+1∈omittedHeights p B ↔ a+1∈B := by
  classical
  simp only [omittedHeights,Finset.mem_filter]
  refine ⟨And.left,fun h=>⟨h,?_⟩⟩
  have he : B.filter (fun k=>k<a+1)=B.erase (a+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun ⟨hk,hlt⟩=>⟨by omega,hk⟩,fun ⟨hne,hk⟩=>⟨hk,by have := hB k hk; omega⟩⟩
  rw [he,Finset.card_erase_of_mem h]
  omega

/-- Exact classification of the labelled intermediate states, including
duplicate heights at the marked row. There is no restriction on residue
assignments and no enumeration assumption. -/
theorem marked_classification (p : ℕ) (hp : 3≤p) (a : ℕ) (P B : Finset ℕ)
    (hP : P⊆Finset.Icc 1 a) (hB : B⊆Finset.Icc 0 a)
    (hcard : 1+P.card+B.card=a+p) :
    RowIrreducible (binaryPrimeAlphabet p) (markedSupport true a) (markedRows P B) ↔
      p-1≤B.card ∧ P=Finset.Icc 1 a \ omittedHeights p B := by
  classical
  revert P B
  induction a with
  | zero =>
    intro P B hP hB hcard
    have hb := Finset.card_le_card hB
    have hb' : B.card≤1 := by simpa using hb
    constructor
    · intro hi
      have := marked_mixed_card_lower p 0 (by omega) P B hi
      omega
    · rintro ⟨h,_⟩
      omega
  | succ a ih =>
    intro P B hP hB hcard
    have hb0 : ∀ j∈B,j≤a+1 := fun j hj=>(Finset.mem_Icc.mp (hB hj)).2
    have hp0 : ∀ j∈P,j≤a+1 := fun j hj=>(Finset.mem_Icc.mp (hP hj)).2
    have hSmall (hc : B.card=p-1) : P=Finset.Icc 1 (a+1) := by
      apply Finset.eq_of_subset_of_card_le hP
      rw [Nat.card_Icc]
      omega
    have hStep (htop : (a+1∈P ∧ a+1∉B) ∨ (a+1∉P ∧ a+1∈B))
        (hm : p-1<B.card) :
        RowIrreducible (binaryPrimeAlphabet p) (markedSupport true (a+1)) (markedRows P B) ↔
        p-1≤B.card ∧ P=Finset.Icc 1 (a+1) \ omittedHeights p B := by
      let P' := P.erase (a+1)
      let B' := B.erase (a+1)
      have hP' : P'⊆Finset.Icc 1 a := by
        intro j hj
        have hE := Finset.mem_erase.mp hj
        have hJ := Finset.mem_Icc.mp (hP hE.2)
        exact Finset.mem_Icc.mpr ⟨hJ.1,by omega⟩
      have hB' : B'⊆Finset.Icc 0 a := by
        intro j hj
        have hE := Finset.mem_erase.mp hj
        have hJ := Finset.mem_Icc.mp (hB hE.2)
        exact Finset.mem_Icc.mpr ⟨hJ.1,by omega⟩
      have hc' : 1+P'.card+B'.card=a+p := by
        rcases htop with ⟨hpT,hbT⟩ | ⟨hpT,hbT⟩
        · simp only [P',B',Finset.card_erase_of_mem hpT,Finset.erase_eq_of_notMem hbT]
          have := Finset.card_pos.mpr ⟨a+1,hpT⟩
          omega
        · simp only [P',B',Finset.erase_eq_of_notMem hpT,Finset.card_erase_of_mem hbT]
          omega
      rw [markedTopContract p a P B hp0 hb0 ((top_degree_iff P B a hp0 hb0).mpr htop)]
      rw [ih P' B' hP' hB' hc']
      have hBcard : p-1≤B'.card := by
        by_cases h : a+1∈B
        · simp only [B',Finset.card_erase_of_mem h]; omega
        · simp only [B',Finset.erase_eq_of_notMem h]; omega
      have hOm := omittedHeights_erase_top p a B hb0
      have hTop := omittedHeights_top p a B hb0 hm
      have hCut : P'=Finset.Icc 1 a \ omittedHeights p B' ↔
          P=Finset.Icc 1 (a+1) \ omittedHeights p B := by
        constructor
        · intro h
          ext j
          by_cases hj : j=a+1
          · subst j
            simp only [Finset.mem_sdiff,Finset.mem_Icc,hTop]
            rcases htop with ⟨ht,hn⟩ | ⟨hn,ht⟩ <;> simp [ht,hn]
          · have hI : j∈Finset.Icc 1 a ↔ j∈Finset.Icc 1 (a+1) := by
              simp only [Finset.mem_Icc]
              omega
            have hM := congrArg (fun S : Finset ℕ => j∈S) h
            simpa [P',B',hOm,Finset.mem_erase,hj,Finset.mem_sdiff,hI] using iff_of_eq hM
        · intro h
          ext j
          by_cases hj : j=a+1
          · subst j
            simp [P']
          · have hI : j∈Finset.Icc 1 a ↔ j∈Finset.Icc 1 (a+1) := by
              simp only [Finset.mem_Icc]
              omega
            have hM := congrArg (fun S : Finset ℕ => j∈S) h
            simpa [P',B',hOm,Finset.mem_erase,hj,Finset.mem_sdiff,hI] using iff_of_eq hM
      exact ⟨fun h=>⟨by omega,hCut.mp h.2⟩,fun h=>⟨hBcard,hCut.mpr h.2⟩⟩
    constructor
    · intro hI
      have hlo := marked_mixed_card_lower p (a+1) (by omega) P B hI
      by_cases he : B.card=p-1
      · exact ⟨hlo,by rw [omittedHeights_empty p B he,Finset.sdiff_empty]; exact hSmall he⟩
      · have hm : p-1<B.card := by omega
        have htop := (top_degree_iff P B a hp0 hb0).mp
          (marked_top_degree p a (by omega) P B hP hB hcard hm hI)
        exact (hStep htop hm).mp hI
    · rintro ⟨hlo,hEq⟩
      by_cases he : B.card=p-1
      · rw [hSmall he]
        exact marked_terminal p (a+1) (by omega) B hb0 he
      · have hm : p-1<B.card := by omega
        have htopMem : a+1∈P ↔ a+1∉B := by
          rw [hEq,Finset.mem_sdiff,omittedHeights_top p a B hb0 hm]
          simp
        have htop : (a+1∈P ∧ a+1∉B) ∨ (a+1∉P ∧ a+1∈B) := by
          by_cases h : a+1∈B
          · exact Or.inr ⟨fun ht=>htopMem.mp ht h,h⟩
          · exact Or.inl ⟨htopMem.mpr h,h⟩
        exact (hStep htop hm).mpr ⟨hlo,hEq⟩

end Erdos1189
