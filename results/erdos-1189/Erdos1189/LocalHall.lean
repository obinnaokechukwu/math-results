module
public import Erdos1189.EscapeMatching

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- The incident rows contain at least one more row than the total digit cost. -/
theorem local_hall (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hi : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U ⊆ usedDigits support R) :
    1 + digitCost p U ≤ (incidentRows support R U).card := by
  classical
  obtain ⟨a,ha⟩ := hi.1
  revert hU hused
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hU hused
    by_contra hbad
    let N := incidentRows support R U
    have hN : N.card ≤ digitCost p U := by
      change ¬ 1 + digitCost p U ≤ N.card at hbad
      omega
    have hHall : ∀ A ⊆ N, A.card ≤ ((digitCopies p U).filter
        fun c => ∃ r ∈ A, c.1 ∈ support r).card := by
      intro A hAN
      let V := U ∩ A.biUnion support
      have hVU : V ⊆ U := Finset.inter_subset_left
      have hEq : (digitCopies p U).filter (fun c => ∃ r ∈ A, c.1 ∈ support r) = digitCopies p V := by
        ext c
        simp [digitCopies_mem,V,Finset.mem_biUnion]
      rw [hEq,digitCopies_card]
      by_cases hV : V = U
      · rw [hV]
        exact (Finset.card_le_card hAN).trans hN
      · by_cases hAe : A = ∅
        · simp [hAe]
        · have hVne : V.Nonempty := by
            obtain ⟨r,hr⟩ := Finset.ne_empty_iff_nonempty.mp hAe
            have hri := Finset.mem_filter.mp (hAN hr)
            have hd := hri.2
            rw [Finset.disjoint_left] at hd
            push Not at hd
            obtain ⟨i,hiS,hiU⟩ := hd
            exact ⟨i,Finset.mem_inter.mpr ⟨hiU,Finset.mem_biUnion.mpr ⟨r,hr,hiS⟩⟩⟩
          have hWne : (U \ V).Nonempty := by
            apply Finset.ne_empty_iff_nonempty.mp
            intro he
            apply hV
            exact Finset.Subset.antisymm hVU (Finset.sdiff_eq_empty_iff_subset.mp he)
          have hWlt : U \ V ⊂ U := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
            obtain ⟨i,hiV⟩ := hVne
            intro he
            have hiW : i ∈ U \ V := he.symm ▸ hVU hiV
            exact (Finset.mem_sdiff.mp hiW).2 hiV
          let M := incidentRows support R (U \ V)
          have hM : 1 + digitCost p (U \ V) ≤ M.card := ih _ hWlt hWne (Finset.sdiff_subset.trans hused)
          have hMN : M ⊆ N := by
            intro r hr
            obtain ⟨hrR,hrd⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨hrR,fun hd => hrd (Finset.disjoint_left.mpr
              fun i hi hw => Finset.disjoint_left.mp hd hi (Finset.mem_sdiff.mp hw).1)⟩
          have hDis : Disjoint A M := by
            refine Finset.disjoint_left.mpr ?_
            intro r hr hm
            obtain ⟨_,hmd⟩ := Finset.mem_filter.mp hm
            apply hmd
            refine Finset.disjoint_left.mpr ?_
            intro i hiS hiW
            exact (Finset.mem_sdiff.mp hiW).2 (Finset.mem_inter.mpr
              ⟨(Finset.mem_sdiff.mp hiW).1,Finset.mem_biUnion.mpr ⟨r,hr,hiS⟩⟩)
          have hUnion : (A ∪ M).card ≤ N.card := Finset.card_le_card (Finset.union_subset hAN hMN)
          rw [Finset.card_union_of_disjoint hDis] at hUnion
          have hCost : digitCost p (U \ V) + digitCost p V = digitCost p U := by
            unfold digitCost
            exact Finset.sum_sdiff hVU
          omega
    obtain ⟨f,hf,hm⟩ := finiteHall N (digitCopies p U) (fun r c => c.1 ∈ support r) hHall
    let g : N → DigitCopy p := fun r => (f r).val
    have hg : Function.Injective g := fun r s h => hf (Subtype.ext h)
    obtain ⟨w,hw⟩ := matched_escape p hp N a g hg
    obtain ⟨r,hr,hR⟩ := incident_projection_cover p support R hi a ha U hU hused w
    let x : N := ⟨r,hr⟩
    exact hw x (hR _ (hm x) ((digitCopies_mem p U _).mp (f x).property))

end Erdos1189
