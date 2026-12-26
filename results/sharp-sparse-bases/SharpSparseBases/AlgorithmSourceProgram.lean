module
public import SharpSparseBases.AlgorithmSourceLoop
import Mathlib.Tactic

/-! Actual entire finite candidate-selection program, including ordered
initial thinning, exact A, current-mark recomputation, minimum-ratio trial
removal and literal union of returned coordinate sides. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]

def sourceVolume : ℕ := R*(∏ i,Fintype.card (Z i))

def sourceGenerator (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) :=
  allSourceTrials order horder seed (orderedThin input) globalN
    (actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin input)) hN costMid costLast

def sourceProgram (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) :
    Option (GridBox R N Z) :=
  (trialLoop (sourceGenerator order horder seed input globalN hN costMid costLast)
      C Finset.univ).map unionTrialBoxes

theorem orderedThin_nonempty (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hE:∀c,(input c).toFinset.Nonempty) : ∀ c,(orderedThin input c).Nonempty := by
  intro c
  obtain ⟨x,hx⟩:=hE c
  obtain ⟨_,y,hy,_⟩:=maximalLinePacking_covers (orderedThin_maximal input c) (by omega) x hx
  exact ⟨y,hy⟩

theorem sourceGenerator_sound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (r:Finset (Fin C)) (t:Trial (Fin C) (GridBox R N Z))
    (ht:t∈sourceGenerator order horder seed input globalN hN costMid costLast r) :
    t.cost=gridBoxCost costMid costLast t.box ∧ ∀ a∈t.marks, boxCovers (fun c=>(input c).toFinset) t.box a := by
  have h:=allSourceTrials_sound order horder seed (orderedThin input) globalN _ hN costMid costLast r t ht
  refine ⟨h.1,?_⟩
  intro a ha
  obtain ⟨x,hx,z,hz,y,hy,he⟩:=((h.2 a).mp ha).2
  exact ⟨x,hx,z,hz,y,hy,(orderedThin_maximal input a).1 he⟩

theorem sourceGenerator_fallback (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(input c).toFinset.Nonempty)
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (r:Finset (Fin C)) (hr:r.Nonempty) :
    ∃ t∈sourceGenerator order horder seed input globalN hN costMid costLast r,0<(newlyServed r t).card :=
  allSourceTrials_fallback order horder seed (orderedThin input) (orderedThin_nonempty input hE) globalN _ hN costMid costLast r hr

theorem sourceProgram_covers (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(input c).toFinset.Nonempty)
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ) :
    ∃ B,sourceProgram order horder seed input globalN hN costMid costLast=some B ∧
      ∀ a,boxCovers (fun c=>(input c).toFinset) B a := by
  let gen:=sourceGenerator order horder seed input globalN hN costMid costLast
  have hg:=sourceGenerator_fallback order horder seed input hE globalN hN costMid costLast
  obtain ⟨ts,ht,_,hu⟩:=trialLoop_covers gen hg C Finset.univ (by simp)
  refine ⟨unionTrialBoxes ts,by simp [sourceProgram,gen,ht],?_⟩
  intro a
  obtain ⟨t,ht1,ha⟩:=hu a (Finset.mem_univ _)
  obtain ⟨r,_,hr⟩:=trialLoop_selected gen hg C Finset.univ ts ht t ht1
  exact unionTrialBoxes_covers _ ts t ht1 a ((sourceGenerator_sound order horder seed input globalN hN costMid costLast r t hr).2 a ha)

theorem sourceProgram_cost (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(input c).toFinset.Nonempty)
    (globalN:ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hm:∀ i,0≤costMid i) (hl:0≤costLast) (rate:ℕ→ℝ) (hmono:Antitone rate)
    (hgood:∀ r:Finset (Fin C),r.Nonempty→∃ t∈sourceGenerator order horder seed input globalN hN costMid costLast r,
      0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤rate r.card) :
    ∃ B,sourceProgram order horder seed input globalN hN costMid costLast=some B ∧
      (∀ a,boxCovers (fun c=>(input c).toFinset) B a) ∧ (gridBoxCost costMid costLast B:ℝ)≤trialBudgetReal rate C := by
  let gen:=sourceGenerator order horder seed input globalN hN costMid costLast
  have hg:=sourceGenerator_fallback order horder seed input hE globalN hN costMid costLast
  obtain ⟨ts,ht,hcost⟩:=trialLoop_real_cost gen rate hmono hgood C Finset.univ (by simp)
  have hs : ∀t∈ts,t.cost=gridBoxCost costMid costLast t.box := by
    intro t ht1
    obtain ⟨r,_,hr⟩:=trialLoop_selected gen hg C Finset.univ ts ht t ht1
    exact (sourceGenerator_sound order horder seed input globalN hN costMid costLast r t hr).1
  have hc : (gridBoxCost costMid costLast (unionTrialBoxes ts):ℝ)≤trialBudgetReal rate C :=
    (Rat.cast_mono (K:=ℝ) (unionTrialBoxes_cost ts costMid costLast hm hl hs)).trans (by simpa using hcost)
  obtain ⟨B,hB,hcov⟩:=sourceProgram_covers order horder seed input hE globalN hN costMid costLast
  have he:sourceProgram order horder seed input globalN hN costMid costLast=some (unionTrialBoxes ts) := by simp [sourceProgram,gen,ht]
  rw [he] at hB
  have heq:=Option.some.inj hB
  subst B
  exact ⟨_,he,hcov,hc⟩

end SharpSparseBases.Algorithm
