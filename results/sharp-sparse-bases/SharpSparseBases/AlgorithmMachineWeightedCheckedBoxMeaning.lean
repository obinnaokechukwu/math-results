module
public import SharpSparseBases.AlgorithmMachineWeightedGreedyPrepared
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedCheckedBox
open SharpSparseBases.Algorithm WeightedGreedy
variable {R C N l d:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem checked_none (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g)
    (hN:0<N) (mult k t:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (h:¬(0<Jmean l mult k (GridRowColumns G) (gridMarks E G)∧0<Kmean l k (GridRowColumns G) (gridMarks E G))):
    checkedCandidate E G hN l mult k t costMid costLast=none:=by
  unfold checkedCandidate;rw [ite_eq_right h]
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem checked_box (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g)
    (hN:0<N) (mult k t:ℕ) (hm:0<mult) (hk:0<k) (costMid:Fin d→ℚ) (costLast:ℚ)
    (word:List (ColumnToken l N))
    (h:0<Jmean l mult k (GridRowColumns G) (gridMarks E G)∧0<Kmean l k (GridRowColumns G) (gridMarks E G))
    (hw:chooseScore (signedTerms l mult k (GridRowColumns G) (gridMarks E G)) [] (columnSupports l N)=some word):
    let Y:=decodeWord hN word
    let rows:=selectRows (fun x=>rowCover (GridRowColumns G x) (gridMarks E G x) Y) (t:ℚ)
    (checkedCandidate E G hN l mult k t costMid costLast).map Trial.box=some (sampleBox g Y rows):=by
  intro Y rows
  unfold checkedCandidate
  rw [ite_eq_left h]
  unfold sampledCandidate weightedOutcome weightedChoice
  rw [hw,WeightedGreedyRoute.exact_threshold mult k t hm hk]
  rfl
omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem box_mask (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F g)
    (hN:0<N) (mult k t:ℕ) (hm:0<mult) (hk:0<k) (costMid:Fin d→ℚ) (costLast:ℚ)
    (word:List (ColumnToken l N))
    (h:0<Jmean l mult k (GridRowColumns G) (gridMarks E G)∧0<Kmean l k (GridRowColumns G) (gridMarks E G))
    (hw:chooseScore (signedTerms l mult k (GridRowColumns G) (gridMarks E G)) [] (columnSupports l N)=some word)
    (order:∀i,List (Z i)):
    let Y:=decodeWord hN word
    let rows:=selectRows (fun x=>rowCover (GridRowColumns G x) (gridMarks E G x) Y) (t:ℚ)
    (checkedCandidate E G hN l mult k t costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)=
      some (Recount.sourceRow (GreedyBox.canonicalOrder order) (sampleBox g Y rows)):=by
  intro Y rows
  have he:=checked_box E G hN mult k t hm hk costMid costLast word h hw
  have e:=congrArg (Option.map (Recount.sourceRow (GreedyBox.canonicalOrder order))) he
  simpa [Option.map_map,Function.comp_def] using e
end SharpSparseBases.Algorithm.Binary.WeightedCheckedBox
