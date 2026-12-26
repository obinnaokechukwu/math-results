module
public import SharpSparseBases.AlgorithmSourceProgram
public import SharpSparseBases.WeightedTelescope
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

theorem trialBudgetReal_eq_sum (rate:ℕ→ℝ) (n:ℕ) :
    trialBudgetReal rate n=∑ i∈Finset.range n,rate (i+1) := by
  induction n with
  | zero=>simp [trialBudgetReal]
  | succ n ih=>simp [trialBudgetReal,Finset.sum_range_succ,ih]

noncomputable def cutoffRate (rate:ℕ→ℝ) (cutoff:ℕ) (fallback:ℝ) (i:ℕ) :=
  rate i+if i≤cutoff then fallback else 0

theorem cutoffRate_antitone (rate:ℕ→ℝ) (hm:Antitone rate) (cutoff:ℕ) (fallback:ℝ)
    (hf:0≤fallback) : Antitone (cutoffRate rate cutoff fallback) := by
  intro i j hij
  unfold cutoffRate
  apply add_le_add (hm hij)
  by_cases h:j≤cutoff
  · simp [h,hij.trans h]
  · simp [h]
    split <;> simp_all

theorem cutoffRate_budget (rate:ℕ→ℝ) (cutoff m:ℕ) (fallback:ℝ) (hf:0≤fallback) :
    trialBudgetReal (cutoffRate rate cutoff fallback) m≤trialBudgetReal rate m+(cutoff:ℝ)*fallback := by
  rw [trialBudgetReal_eq_sum,trialBudgetReal_eq_sum]
  unfold cutoffRate
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hsub : ((Finset.range m).filter fun i=>i+1≤cutoff)⊆Finset.range cutoff := by
    intro i hi
    exact Finset.mem_range.mpr (by have :=(Finset.mem_filter.mp hi).2;omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hf)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]

omit [∀ i,Fintype (Z i)] in
theorem singleTrials_cost_exact (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (r:Finset (Fin C)) (costMid:Fin d→ℚ) (costLast:ℚ)
    (t:Trial (Fin C) (GridBox R N Z)) (ht:t∈allSingleTrials order E r costMid costLast) :
    t.cost=1+∑ i,costMid i+costLast := by
  unfold allSingleTrials at ht
  obtain ⟨x,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨z,_,ht⟩:=List.mem_flatMap.mp ht
  obtain ⟨y,_,hy⟩:=List.mem_filterMap.mp ht
  split at hy
  · simp only [Option.some.injEq] at hy
    subst t
    exact singleTrial_cost _ _ _ _
  · simp at hy

theorem sourceGenerator_fallback_ratio (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(input c).toFinset.Nonempty)
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast)
    (r:Finset (Fin C)) (hr:r.Nonempty) :
    ∃ t∈sourceGenerator order horder seed input globalN hN costMid costLast r,
      0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤1+(∑ i,(costMid i:ℝ))+costLast := by
  let E:=orderedThin input
  obtain ⟨t,ht,hpos⟩:=singleTrials_fallback order horder E (orderedThin_nonempty input hE) r hr costMid costLast
  have hsound:=singleTrials_sound order E r costMid costLast t ht
  have hcost : 0≤t.cost := by rw [hsound.1]; exact sourceTrial_cost_nonneg costMid costLast hm hl _
  obtain ⟨q,hq,hqp,hqr⟩:=allSourceTrials_includes_ratio order horder seed E globalN _ hN costMid costLast r t
    (Or.inr (Or.inr ht)) hsound.1 hcost hsound.2.2.2 hpos
  refine ⟨q,hq,hqp,(Rat.cast_mono (K:=ℝ) hqr).trans ?_⟩
  have hh : ratio r t≤t.cost := by
    unfold ratio
    exact div_le_self hcost (by exact_mod_cast hpos)
  have hc:=Rat.cast_mono (K:=ℝ) hh
  rw [singleTrials_cost_exact order E r costMid costLast t ht] at hc
  push_cast at hc
  exact hc

theorem sourceProgram_charge_bound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(input c).toFinset.Nonempty)
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hm:∀ i,0≤costMid i) (hl:0≤costLast) (hC:0<C) (cutoff:ℕ)
    (coef J L W:ℝ) (hc:0≤coef) (hJ:0≤J) (hL:0<L) (hW:1≤W)
    (hmW:∀ i,(costMid i:ℝ)≤W) (hlW:(costLast:ℝ)≤W)
    (hgood:∀ r:Finset (Fin C),cutoff<r.card→∃ t∈sourceGenerator order horder seed input globalN hN costMid costLast r,
      0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤WeightedAsymptotic.charge C (d+2) coef J L r.card) :
    ∃ B,sourceProgram order horder seed input globalN hN costMid costLast=some B ∧
      (∀ a,boxCovers (fun c=>(input c).toFinset) B a) ∧
      (gridBoxCost costMid costLast B:ℝ)≤coef*(C:ℝ)*(J+(d+2:ℕ))/L+(cutoff:ℝ)*(d+2:ℕ)*W := by
  let rate:=WeightedAsymptotic.charge C (d+2) coef J L
  let f:ℝ:=(d+2:ℕ)*W
  have hf : 0≤f := by unfold f; positivity
  have hmono := cutoffRate_antitone rate (WeightedAsymptotic.charge_antitone hC hc hL) cutoff f hf
  have hrate : ∀ r:Finset (Fin C),r.Nonempty→
      ∃ t∈sourceGenerator order horder seed input globalN hN costMid costLast r,
        0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤cutoffRate rate cutoff f r.card := by
    intro r hr
    by_cases hsmall:r.card≤cutoff
    · obtain ⟨t,ht,hp,hcst⟩:=sourceGenerator_fallback_ratio order horder seed input hE globalN hN costMid costLast hm hl r hr
      have hms : ∑ i,(costMid i:ℝ)≤(d:ℝ)*W := by simpa using (Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin d))) (f:=fun i=>(costMid i:ℝ)) (g:=fun _=>W) fun i _=>hmW i)
      have hfb : 1+∑ i,(costMid i:ℝ)+costLast≤f := by unfold f; push_cast; nlinarith
      have hn : 0≤rate r.card := WeightedAsymptotic.charge_nonneg hC hc hJ hL _
      refine ⟨t,ht,hp,(hcst.trans hfb).trans ?_⟩
      unfold cutoffRate
      rw [ite_eq_left hsmall]
      linarith
    · obtain ⟨t,ht,hp,hcst⟩:=hgood r (lt_of_not_ge hsmall)
      exact ⟨t,ht,hp,by simpa [cutoffRate,hsmall,rate] using hcst⟩
  obtain ⟨B,hB,hcov,hcost⟩:=sourceProgram_cost order horder seed input hE globalN hN costMid costLast hm hl _ hmono hrate
  refine ⟨B,hB,hcov,hcost.trans ?_⟩
  refine (cutoffRate_budget rate cutoff C f hf).trans ?_
  rw [trialBudgetReal_eq_sum]
  have hh:=WeightedAsymptotic.charge_sum (m:=C) (h:=d+2) (J:=J) hc hL
  exact add_le_add (by exact hh) (by unfold f; ring_nf; exact le_rfl)

end SharpSparseBases.Algorithm
