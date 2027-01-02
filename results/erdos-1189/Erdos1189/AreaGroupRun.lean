module
public import Erdos1189.ShortTraceGroups
public import Erdos1189.PrimeDigitCost
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Genuine processing record: a nonempty group of still-unprocessed
digits and exactly its modified-cost number of short rows. -/
abbrev AreaGroupStep (N:ℕ) := Finset (Digit N)×Finset ℕ

inductive AreaGroupRun (N L:ℕ) : Finset (Digit N)→Finset ℕ→List (AreaGroupStep N)→Finset ℕ→Prop
  | done (A:Finset ℕ) : AreaGroupRun N L ∅ A [] A
  | step {U V:Finset (Digit N)} {A W:Finset ℕ}
      {tail:List (AreaGroupStep N)} {remaining:Finset ℕ}
      (hV:V.Nonempty) (hSub:V⊆U)
      (hW:W⊆shortContainedRows (modulusSupport N) A U V L)
      (hCost:W.card=twoDigitCost (digitAlphabet N) V)
      (hTail:AreaGroupRun N L (U\V) (A\W) tail remaining) :
      AreaGroupRun N L U A ((V,W)::tail) remaining

/-- Greedy grouping is performed on the original full irreducible set;
the invariant says previously recorded rows cannot meet remaining
digits. Every recursive step removes a real nonempty digit group. -/
theorem area_group_run_exists (S:Finset ℕ) (hI:Irreducible S) :
    ∃ steps remaining,
      AreaGroupRun (commonPeriod S) (Nat.clog 2 (2*S.card))
        (univ.filter (fun i:Digit (commonPeriod S)=>5≤digitAlphabet _ i)) S steps remaining := by
  classical
  let N:=commonPeriod S
  let L:=Nat.clog 2 (2*S.card)
  let support:=modulusSupport N
  let p:=digitAlphabet N
  have hR:RowIrreducible p support S:=(irreducible_iff_primeDigit S hI.1.1).mp hI
  have hUsed:usedDigits support S=(univ:Finset (Digit N)):=usedDigits_commonPeriod S hI.1.1
  have aux (U:Finset (Digit N)) :
      ∀ A:Finset ℕ,A⊆S→(∀ r∈S,(U∩support r).Nonempty → r∈A) →
      ∃ steps remaining,AreaGroupRun N L U A steps remaining := by
    induction U using Finset.strongInductionOn with
    | _ U ih=>
      intro A hAS hInv
      by_cases hU:U.Nonempty
      · have hused:U⊆usedDigits support S:=by rw [hUsed];exact subset_univ _
        obtain ⟨V,hV,hVU,hC⟩:=short_trace_group_cutoff p
          (digitAlphabet_ge_two N) support S hR U hU hused
        have hClass:shortContainedRows support S U V L⊆shortContainedRows support A U V L:=by
          intro r hr
          obtain ⟨hrS,hn,hl,hsub⟩:=mem_filter.mp hr
          exact mem_filter.mpr ⟨hInv r hrS hn,hn,hl,hsub⟩
        obtain ⟨W,hW,hWcard⟩:=exists_subset_card_eq hC.le
        have hlt:U\V⊂U:=by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
          obtain ⟨i,hi⟩:=hV
          intro he
          have hh:i∈U\V:=he.symm▸hVU hi
          exact (mem_sdiff.mp hh).2 hi
        have hNext:∀ r∈S,((U\V)∩support r).Nonempty → r∈A\W := by
          intro r hr hh
          obtain ⟨i,hi⟩:=hh
          have hiU: i∈U:=(mem_sdiff.mp (mem_inter.mp hi).1).1
          have hiS:i∈support r:=(mem_inter.mp hi).2
          have hrA:=hInv r hr ⟨i,mem_inter.mpr ⟨hiU,hiS⟩⟩
          refine mem_sdiff.mpr ⟨hrA,?_⟩
          intro hrW
          have hSub:U∩support r⊆V:=(mem_filter.mp (hW hrW)).2.2.2
          exact (mem_sdiff.mp (mem_inter.mp hi).1).2 (hSub (mem_inter.mpr ⟨hiU,hiS⟩))
        obtain ⟨steps,rem,hRec⟩:=ih _ hlt (A\W) (sdiff_subset.trans hAS) hNext
        exact ⟨(V,W)::steps,rem,AreaGroupRun.step hV hVU (hW.trans hClass) hWcard hRec⟩
      · have he:=not_nonempty_iff_eq_empty.mp hU
        subst U
        exact ⟨[],A,AreaGroupRun.done A⟩
  exact aux _ S Subset.rfl (fun r hr _=>hr)

/-- Every run partitions the initial original rows into its recorded
classes and the final untouched rows. -/
theorem AreaGroupRun.row_card {N L:ℕ} {U:Finset (Digit N)} {A:Finset ℕ}
    {steps:List (AreaGroupStep N)} {remaining:Finset ℕ}
    (h:AreaGroupRun N L U A steps remaining) :
    (steps.map (fun step=>step.2.card)).sum+remaining.card=A.card := by
  induction h with
  | done A=>simp
  | @step U V A W tail remaining hV hSub hW hCost hTail ih=>
    have hWA:W⊆A:=hW.trans (filter_subset _ _)
    have hc:=card_sdiff_add_card_eq_card hWA
    simp only [List.map_cons,List.sum_cons]
    omega

theorem AreaGroupRun.digit_card {N L:ℕ} {U:Finset (Digit N)} {A:Finset ℕ}
    {steps:List (AreaGroupStep N)} {remaining:Finset ℕ}
    (h:AreaGroupRun N L U A steps remaining) :
    (steps.map (fun step=>step.1.card)).sum=U.card := by
  induction h with
  | done A=>simp
  | @step U V A W tail remaining hV hSub hW hCost hTail ih=>
    have hc:=card_sdiff_add_card_eq_card hSub
    simp only [List.map_cons,List.sum_cons]
    omega

end Erdos1189
