module
public import Erdos1189.ShortTraceGroups
public import Erdos1189.PrimeDigitCost

@[expose] public section
namespace Erdos1189

/-- Lemma 4.1 on the literal digits of the common period of an irreducible
set of integer moduli. The more general labelled-row theorem is used with
its exact CRT support, all of whose digits are genuinely used. -/
theorem short_trace_group_integer (S : Finset ℕ) (hI : Irreducible S)
    (U : Finset (Digit (commonPeriod S))) (hU : U.Nonempty) :
    ∃ V : Finset (Digit (commonPeriod S)), V.Nonempty ∧ V⊆U ∧
      twoDigitCost (digitAlphabet (commonPeriod S)) V <
        (shortContainedRows (modulusSupport (commonPeriod S)) S U V (Nat.clog 2 (2*S.card))).card := by
  have hS := hI.1.1
  apply short_trace_group_cutoff _ (digitAlphabet_ge_two _) _ _
    ((irreducible_iff_primeDigit S hS).mp hI) U hU
  rw [usedDigits_commonPeriod S hS]
  exact Finset.subset_univ _

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- Record exactly m of the strictly more than m available short rows.
They miss every remaining digit, and the cost of that remainder drops by
exactly the recorded cardinality. -/
theorem short_trace_record (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U⊆usedDigits support R) :
    ∃ V : Finset ι, ∃ J : Finset ρ,
      V.Nonempty ∧ V⊆U ∧ U\V⊂U ∧
      twoDigitCost p V < (shortContainedRows support R U V (Nat.clog 2 (2*R.card))).card ∧
      J⊆shortContainedRows support R U V (Nat.clog 2 (2*R.card)) ∧
      J.card=twoDigitCost p V ∧
      (∀ r∈J,Disjoint (support r) (U\V)) ∧
      twoDigitCost p (U\V)+J.card=twoDigitCost p U := by
  classical
  obtain ⟨V,hVne,hVU,hmore⟩ := short_trace_group_cutoff p hp support R hI U hU hused
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq hmore.le
  refine ⟨V,J,hVne,hVU,?_,hmore,hJ,hcard,?_,?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,?_⟩
    obtain ⟨i,hi⟩ := hVne
    intro he
    have hi' : i∈U\V := he.symm ▸ hVU hi
    exact (Finset.mem_sdiff.mp hi').2 hi
  · intro r hr
    have htrace := (Finset.mem_filter.mp (hJ hr)).2.2.2
    apply Finset.disjoint_left.mpr
    intro i hi hW
    exact (Finset.mem_sdiff.mp hW).2 (htrace (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hW).1,hi⟩))
  · rw [hcard]
    exact Finset.sum_sdiff hVU

end Erdos1189
