module
public import Erdos1189.BinaryTraceCount
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def shortContainedRows (support : ρ→Finset ι) (R : Finset ρ) (U V : Finset ι) (L : ℕ) : Finset ρ :=
  R.filter fun r => (U∩support r).Nonempty ∧ (U∩support r).card≤L ∧ U∩support r⊆V

/-- The genuine short-trace group: strictly more than the p-2-copy cost
many short rows have their entire remaining trace inside the group. -/
theorem short_trace_group (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U⊆usedDigits support R)
    (L : ℕ) (hBudget : R.card≤2^L) :
    ∃ V : Finset ι,V.Nonempty ∧ V⊆U ∧ twoDigitCost p V < (shortContainedRows support R U V L).card := by
  classical
  obtain ⟨a,ha⟩ := hI.1
  let N := incidentRows support R U
  let S := shortContainedRows support R U U L
  have hN (r : ρ) (hr : r∈N) : (U∩support r).Nonempty := by
    have hd := (Finset.mem_filter.mp hr).2
    rw [Finset.disjoint_left] at hd
    push Not at hd
    obtain ⟨i,his,hiU⟩ := hd
    exact ⟨i,Finset.mem_inter.mpr ⟨hiU,his⟩⟩
  by_cases hHall : ∀ A⊆S, A.card≤((twoCopies p U).filter fun c => ∃ r∈A,c.1∈support r).card
  · obtain ⟨f,hf,hm⟩ := finiteHall S (twoCopies p U) (fun r c=>c.1∈support r) hHall
    let g : S→TwoCopy p := fun r=>(f r).val
    have hg : Function.Injective g := fun r s he=>hf (Subtype.ext he)
    obtain ⟨b,hbi,hb⟩ := matched_two_survivors p hp S a g hg
    let T := R.filter fun r=>L<(U∩support r).card
    have hT : T.card≤2^L := (Finset.card_le_card (Finset.filter_subset _ _)).trans hBudget
    obtain ⟨z,hz⟩ := binary_long_escape support a U (zeroWord p hp) b hbi T L hT
      (fun r hr=>(Finset.mem_filter.mp hr).2)
    obtain ⟨r,hr,hHit⟩ := incident_projection_cover p support R hI a ha U hU hused
      (binaryWord U (zeroWord p hp) b z)
    have hrR := (Finset.mem_filter.mp hr).1
    by_cases hshort : (U∩support r).card≤L
    · have hrS : r∈S := Finset.mem_filter.mpr ⟨hrR,hN r hr,hshort,Finset.inter_subset_left⟩
      let x : S := ⟨r,hrS⟩
      have hi : (g x).1∈U := (twoCopies_mem p U _).mp (f x).property
      have hh := hHit (g x).1 (hm x) hi
      have hh' : b (g x).1 (z ⟨(g x).1,hi⟩)=a r (g x).1 := by simpa [binaryWord,hi] using hh
      exact False.elim (hb x _ hh')
    · have hrT : r∈T := Finset.mem_filter.mpr ⟨hrR,lt_of_not_ge hshort⟩
      exact False.elim (hz r hrT hHit)
  · push Not at hHall
    obtain ⟨A,hAS,hDef⟩ := hHall
    let V := U∩A.biUnion support
    have hVU : V⊆U := Finset.inter_subset_left
    have hEq : (twoCopies p U).filter (fun c=>∃ r∈A,c.1∈support r)=twoCopies p V := by
      ext c
      simp [twoCopies_mem,V,Finset.mem_biUnion]
    rw [hEq,twoCopies_card] at hDef
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r,hr⟩ := hAne
    have hrS := Finset.mem_filter.mp (hAS hr)
    obtain ⟨i,hi⟩ := hrS.2.1
    have hVne : V.Nonempty := ⟨i,Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
      Finset.mem_biUnion.mpr ⟨r,hr,(Finset.mem_inter.mp hi).2⟩⟩⟩
    have hSub : A⊆shortContainedRows support R U V L := by
      intro r hr
      have hs := Finset.mem_filter.mp (hAS hr)
      refine Finset.mem_filter.mpr ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
      intro i hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1,
        Finset.mem_biUnion.mpr ⟨r,hr,(Finset.mem_inter.mp hi).2⟩⟩
    exact ⟨V,hVne,hVU,hDef.trans_le (Finset.card_le_card hSub)⟩

/-- The literal manuscript cutoff L = ceil(log₂(2k)) for k rows. -/
theorem short_trace_group_cutoff (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U⊆usedDigits support R) :
    ∃ V : Finset ι,V.Nonempty ∧ V⊆U ∧ twoDigitCost p V <
      (shortContainedRows support R U V (Nat.clog 2 (2*R.card))).card := by
  apply short_trace_group p hp support R hI U hU hused
  exact (show R.card≤2*R.card by omega).trans (Nat.le_pow_clog (by decide) _)

end Erdos1189
