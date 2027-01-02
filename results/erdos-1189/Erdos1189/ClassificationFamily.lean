module
public import Erdos1189.TwoPrimeClassificationBridge
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem heightModulus_dvd_exhaustive (p a n : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (hn : 2≤n) (hd : n∣heightModulus p true a) :
    ∃ b h, h≤a ∧ (b=false → 1≤h) ∧ n=heightModulus p b h := by
  have hn0 : n≠0 := by omega
  have hN := heightModulus_ne_zero p a true hp.pos
  have hF := (Nat.factorization_le_iff_dvd hn0 hN).mpr hd
  have h2 : n.factorization 2≤a := by
    have h := hF 2
    simpa [heightModulus_factorization _ _ _ hp,show (2:ℕ)≠p by omega] using h
  have hp1 : n.factorization p≤1 := by
    have h := hF p
    simpa [heightModulus_factorization _ _ _ hp,show p≠2 by omega] using h
  let b : Bool := decide (n.factorization p=1)
  let h := n.factorization 2
  have he : n=heightModulus p b h := by
    apply Nat.eq_of_factorization_eq hn0 (heightModulus_ne_zero p h b hp.pos)
    intro q
    rw [heightModulus_factorization _ _ _ hp]
    by_cases hq : q=2
    · subst q
      simp [h,show (2:ℕ)≠p by omega]
    · by_cases hq' : q=p
      · subst q
        simp only [hq,ite_false,eq_self,and_true,zero_add,b,decide_eq_true_eq]
        split <;> omega
      · have H := hF q
        simp [heightModulus_factorization _ _ _ hp,hq,hq'] at H
        simp [hq,hq',H]
  refine ⟨b,h,h2,?_,he⟩
  intro hb
  by_contra hn1
  have hz : h=0 := by omega
  rw [he,hb,hz] at hn
  simp [heightModulus] at hn

theorem classified_exhaustive (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (S : Finset ℕ) (hS : ValidModuli S) (hd :∀ n∈S,n∣heightModulus p true a)
    (htop : heightModulus p true a∈S) :
    ∃ P B, P⊆Finset.Icc 1 a ∧ B⊆Finset.range a ∧ S=classifiedModuli p a P B := by
  classical
  let P := (Finset.Icc 1 a).filter fun h=>heightModulus p false h∈S
  let B := (Finset.range a).filter fun h=>heightModulus p true h∈S
  refine ⟨P,B,Finset.filter_subset _ _,Finset.filter_subset _ _,?_⟩
  ext n
  constructor
  · intro hn
    obtain ⟨b,h,hle,hpos,he⟩:=heightModulus_dvd_exhaustive p a n hp hp3 (hS n hn) (hd n hn)
    change n∈(markedRows P B).image (markedModulus p a)
    cases b with
    | false =>
      exact Finset.mem_image.mpr ⟨some (false,h),(pure_mem_markedRows P B h).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos rfl,hle⟩,he ▸ hn⟩),he.symm⟩
    | true =>
      by_cases hh : h=a
      · subst h
        exact Finset.mem_image.mpr ⟨none,mark_mem_markedRows P B,he.symm⟩
      · exact Finset.mem_image.mpr ⟨some (true,h),(mixed_mem_markedRows P B h).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he ▸ hn⟩),he.symm⟩
  · intro hn
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hn
    rw [←he]
    cases r with
    | none => exact htop
    | some r =>
      rcases r with ⟨b,h⟩
      cases b with
      | false => exact (Finset.mem_filter.mp ((pure_mem_markedRows P B h).mp hr)).2
      | true => exact (Finset.mem_filter.mp ((mixed_mem_markedRows P B h).mp hr)).2

private theorem omitted_subset (p : ℕ) (B : Finset ℕ) : omittedHeights p B⊆B :=
  Finset.filter_subset _ _

theorem omitted_empty_of_le (p : ℕ) (B : Finset ℕ) (hc : B.card≤p-1) :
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

theorem omitted_card (p a : ℕ) (hp : 3≤p) (B : Finset ℕ) (hB : B⊆Finset.Icc 0 a) :
    (omittedHeights p B).card=B.card-(p-1) := by
  classical
  revert B
  induction a with
  | zero =>
    intro B hB
    have h := Finset.card_le_card hB
    have h1 : B.card≤1 := by simpa using h
    rw [omitted_empty_of_le p B (by omega),Finset.card_empty]
    omega
  | succ a ih =>
    intro B hB
    by_cases hlo : B.card≤p-1
    · rw [omitted_empty_of_le p B hlo,Finset.card_empty]; omega
    have hm : p-1<B.card := by omega
    have hBound : ∀ j∈B,j≤a+1 := fun j hj=>(Finset.mem_Icc.mp (hB hj)).2
    let B' := B.erase (a+1)
    have hB' : B'⊆Finset.Icc 0 a := by
      intro j hj
      have h := Finset.mem_erase.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,by have := hBound j h.2; omega⟩
    have hInd := ih B' hB'
    rw [show B'=B.erase (a+1) by rfl,omittedHeights_erase_top p a B hBound] at hInd
    have hTop := omittedHeights_top p a B hBound hm
    by_cases ht : a+1∈B
    · rw [Finset.card_erase_of_mem (hTop.mpr ht),Finset.card_erase_of_mem ht] at hInd
      have hpos := Finset.card_pos.mpr ⟨a+1,hTop.mpr ht⟩
      omega
    · rw [Finset.erase_eq_of_notMem (fun h=>ht (hTop.mp h)),Finset.erase_eq_of_notMem ht] at hInd
      exact hInd

theorem omitted_positive (p : ℕ) (hp : 3≤p) (B : Finset ℕ) :
    ∀ j∈omittedHeights p B, 1≤j := by
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  by_contra hn
  have hz : j=0 := by omega
  subst j
  have he : B.filter (fun k=>k<0)=∅ := by ext k; simp
  rw [he,Finset.card_empty] at h
  omega

def equalityModuli (p a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  classifiedModuli p a (Finset.Icc 1 a \ omittedHeights p B) B

theorem equalityModuli_card (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (B : Finset ℕ) (hB : B⊆Finset.range a) (hc : p-1≤B.card) :
    (equalityModuli p a B).card=a+p := by
  rw [equalityModuli,classified_card p a hp hp3 _ B hB,Finset.card_sdiff_of_subset]
  · rw [Nat.card_Icc,omitted_card p a hp3 B (fun j hj=>Finset.mem_Icc.mpr
      ⟨Nat.zero_le _,Nat.le_of_lt (Finset.mem_range.mp (hB hj))⟩)]
    have hb : B.card≤a := by simpa using Finset.card_le_card hB
    omega
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨omitted_positive p hp3 B j hj,
      Nat.le_of_lt (Finset.mem_range.mp (hB (omitted_subset p B hj)))⟩

theorem equalityModuli_irreducible (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (B : Finset ℕ) (hB : B⊆Finset.range a) (hc : p-1≤B.card) :
    Irreducible (equalityModuli p a B) := by
  have h := equalityModuli_card p a hp hp3 B hB hc
  rw [equalityModuli,classified_card p a hp hp3 _ B hB] at h
  exact (classified_irreducible_iff p a hp hp3 _ B Finset.sdiff_subset hB h).mpr ⟨hc,rfl⟩

theorem classification (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (S : Finset ℕ) (hS : ValidModuli S) (hd :∀ n∈S,n∣heightModulus p true a)
    (htop : heightModulus p true a∈S) (hcard : S.card=a+p) :
    Irreducible S ↔ ∃ B : Finset ℕ,B⊆Finset.range a ∧ p-1≤B.card ∧ S=equalityModuli p a B := by
  constructor
  · intro hI
    obtain ⟨P,B,hP,hB,he⟩:=classified_exhaustive p a hp hp3 S hS hd htop
    rw [he,classified_card p a hp hp3 P B hB] at hcard
    rw [he] at hI
    obtain ⟨hc,hP'⟩:=(classified_irreducible_iff p a hp hp3 P B hP hB hcard).mp hI
    exact ⟨B,hB,hc,by rw [he,hP']; rfl⟩
  · rintro ⟨B,hB,hc,he⟩
    rw [he]
    exact equalityModuli_irreducible p a hp hp3 B hB hc

end Erdos1189
