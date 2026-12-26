module
public import SharpSparseBases.AlgorithmMachineWeightedAttemptLoop
public import SharpSparseBases.AlgorithmMachineThresholdTriplesSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm WeightedGreedy
theorem threshold_mem (r g:ℕ) (q:Triple) (hq:q∈thresholdAttempts r g):
    0<q.1 ∧ q.1≤r ∧ 0<q.2.1 ∧ q.2.1≤r ∧ q.2.2≤2*r*g:=by
  unfold thresholdAttempts at hq
  obtain ⟨l,hl,hq⟩:=List.mem_flatMap.mp hq
  obtain ⟨k,hk,hq⟩:=List.mem_flatMap.mp hq
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
  have hl':=List.mem_range.mp hl
  have hk':=List.mem_range.mp hk
  have ht':=List.mem_range.mp ht
  have hkR:k+2≤r:=by omega
  have hT:2*g*(k+2)≤2*r*g:=by nlinarith [Nat.mul_le_mul_left g hkR]
  change 0<l+1 ∧ l+1≤r ∧ 0<k+2 ∧ k+2≤r ∧ t+1≤2*r*g
  omega
variable {R C N d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
variable {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {draw:GridDraw Z b}
noncomputable def allChecked (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw) (hN:0<N)
    (r g:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ):List (Trial (Fin C) (GridBox R N Z)):=
  (thresholdAttempts r g).filterMap (fun q=>checkedCandidate E G hN q.1 g q.2.1 q.2.2 costMid costLast)
theorem checked_trials_exact (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw) (hN:0<N)
    (r g:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ):
    allChecked E G hN r g costMid costLast=(List.range r).flatMap fun l0=>
      let l:=l0+1
      (List.range (min l r-1)).flatMap fun k0=>
        let k:=k0+2
        (List.range (2*g*k)).filterMap fun t0=>checkedCandidate E G hN l g k (t0+1) costMid costLast:=by
  simp [allChecked,thresholdAttempts,List.filterMap_flatMap,List.filterMap_map]
theorem source_masks (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw) (hN:0<N)
    (r g:ℕ) (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ):
    (thresholdAttempts r g).filterMap (attemptMask E G hN g order costMid costLast)=
      (allChecked E G hN r g costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box):=by
  simp only [allChecked,List.map_filterMap]
  rfl
theorem encoded_thresholds (X:ℕ) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (G:RetainedGrid F draw)
    (hR:0<R) (hC:0<C) (hN:0<N) (r g:ℕ) (hg:0<g) (hgr:g≤r)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X)
    (hScalar:∀ l k,0<l→l≤r→0<k→k≤r→RawArgmax.integerScalar R C N l g k≤X)
    (order:∀i,List (Z i)) (costMid:Fin d→ℚ) (costLast:ℚ):
    let I:=GridRowColumns G
    let marks:=gridMarks E G
    let mid:=GreedyBox.middleMask order (fun i=>Finset.univ.image (draw i))
    let src:=WeightedAttemptCopy.raw R C N g (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks) mid
    let L:=1+2*r^4*recBound R N mid.length
    let masks:=(allChecked E G hN r g costMid costLast).map (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    ∃ n≤2*r^4*cycleP X (2*r*g) mid.length L+2,Ticks (TM2.step machine) n
      (state (some .next) none (WeightedRawAttemptRearm.parked [false]) src
        ((thresholdAttempts r g).reverse.flatMap ThresholdTriples.tripleRecord++[false]) (fun _=>[]))
      (state none none (WeightedRawAttemptRearm.parked (TrialList.queueWire masks)) src [] (fun _=>[])):=by
  intro I marks mid src L masks
  let xs:=(thresholdAttempts r g).reverse
  have hCount:xs.length≤2*r^4:=by simpa [xs] using thresholdAttempts_length r g hgr
  have hvalid:∀ q∈xs,valid R C N g X (2*r*g) q:=by
    intro q hq
    have h:=threshold_mem r g q (List.mem_reverse.mp hq)
    exact ⟨h.1,h.2.2.1,h.2.2.2.2,hScalar _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  have hL:(TrialList.queueWire []).length+xs.length*recBound R N mid.length≤L:=by
    change 1+xs.length*recBound R N mid.length≤1+2*r^4*recBound R N mid.length
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hCount) _
  obtain ⟨n,hn,h⟩:=loop X (2*r*g) L E G hR hC hN g hg hRX hCX hNX order costMid costLast xs [] hvalid hL
  have hwire:wire xs=(thresholdAttempts r g).reverse.flatMap ThresholdTriples.tripleRecord++[false]:=rfl
  have hresult:xs.reverse.filterMap (attemptMask E G hN g order costMid costLast)++[]=masks:=by
    simp [xs,masks,source_masks]
  change Ticks (TM2.step machine) n (state (some .next) none (WeightedRawAttemptRearm.parked [false]) src (wire xs) (fun _=>[]))
    (state none none (WeightedRawAttemptRearm.parked (TrialList.queueWire (xs.reverse.filterMap (attemptMask E G hN g order costMid costLast)++[]))) src [] (fun _=>[])) at h
  rw [hwire,hresult] at h
  exact ⟨n,hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCount) 2),h⟩
end SharpSparseBases.Algorithm.Binary.WeightedAttemptCycle
