module
public import SharpSparseBases.AlgorithmMachineGridGoodRowsGuard
public import SharpSparseBases.AlgorithmMachineWeightedThresholdSource
import Mathlib.Tactic

/-! The exact source branches for one class/length group. The physical
threshold master consumes the actual selected/trimmed grid, and the
good-row test is the actual physical dense-table nonzero guard. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Nonempty (Z i)] in
theorem sampled_group (order:∀i,List (Z i)) (ho:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A v:ℕ)
    (remaining:Finset (Fin C)) (b:Fin d→ℕ) (hN:0<N) (costMid:Fin d→ℚ) (costLast:ℚ):
    let r:=remaining.card
    let E':=restrictRemaining E remaining
    let F:=dyadicClass E' v
    let mult:=2^v
    let P:=32*A*(v+1)^2
    let T:=r*∏ i,b i
    let T0:=T/(mult*P)
    let a:=8*(d+2)
    let B:ℚ:=((T/(2*ceilRoot (4*(d+2)) globalN):ℕ):ℚ)^a
    sampledLengthsTrial order ho seed E globalN A v remaining b hN costMid costLast=
      if F=∅ ∨ T0=0 then [] else
        let g:=gridChoose (fun s=>order s.1) (slotsOrder b) F fullGridSupport
          (fullGridSeed (fun i _=>seed i)) a B ((R:ℚ)*T)
        let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
        let G:=trimGrid S (siteOrder b N) T0
        if (DenseRowRead.dense (GridRowColumns G)).any id then
          allChecked E' G hN r mult costMid costLast else []:=by
  dsimp only
  unfold sampledLengthsTrial
  split
  · simp_all
  · rename_i h
    have hT:0<remaining.card*(∏ i,b i)/(2^v*(32*A*(v+1)^2)):=by
      exact Nat.pos_of_ne_zero (fun z=>h (Or.inr z))
    rw [GridGoodRowsGuard.exact_guard _ _ hT]
    simp only [decide_eq_true_eq,checked_trials_exact]
    split <;> split <;> simp_all only [Finset.ne_empty_iff_nonempty,not_true_eq_false,not_false_eq_true,Finset.not_nonempty_empty,ite_true,ite_false]

end SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
