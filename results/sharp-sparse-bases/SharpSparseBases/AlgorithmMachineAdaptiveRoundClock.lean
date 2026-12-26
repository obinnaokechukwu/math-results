module
public import SharpSparseBases.AlgorithmMachineRoundFeedbackTape
public import SharpSparseBases.AlgorithmMachineRoundActualSource
public import SharpSparseBases.AlgorithmSourceCounts
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource ClearedRound
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sourceRoundBound (u:ℕ) (order:∀i,List (Z i)) (weights:List ℕ) (requests:List Recount.Request) (K:ℕ) :ℕ:=
  priceBound u (2*K+2*C+2) K C (Recount.recountWire requests).length
    (WeightScan.rawWeights (2*u+1) weights).length (sourceCandidateBound d R N C (∏i,(order i).length))
theorem priceBound_mono (u M K C I W:ℕ) {a b:ℕ} (h:a≤b):
    priceBound u M K C I W a≤priceBound u M K C I W b:=by
  unfold priceBound DynamicRound.limit TrialList.limit Round.roundClock BestScan.scanClock
  gcongr
theorem actual_feedback_bound (u D:ℕ) (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (seed:∀i,Z i) (hN:0<N) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (weight:Recount.Label R N Z→ℕ) (costMid:Fin d→ℚ) (costLast:ℚ) (r:Finset (Fin C)):
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let ts:=sourceGenerator order ho seed inc N hN costMid costLast r
    let req:=Recount.sourceRequests O (ThinScan.sourceRetained inc)
    let weights:=O.map weight
    1+DynamicRound.clock u (2*O.length+2*C+2) D O.length C (TrialList.sourceBoxes O ts).length
       ((sourceRecords O weight D r ts).length-1) (Bitmap.mask r) weights req+(2*(2*u+1)+3)+1≤
      sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length:=by
  intro O ts req weights
  have hB:ts.length≤sourceCandidateBound d R N C (∏i,(order i).length):=
    sourceGenerator_length_bound order ho seed inc N hN costMid costLast r
  have hCount:(sourceRecords O weight D r ts).length-1≤ts.length:=by
    unfold sourceRecords
    simp only [List.length_map]
    exact (Nat.sub_le _ _).trans (List.length_filter_le _ _)
  have hLen:(TrialList.sourceBoxes O ts).length=ts.length:=by simp [TrialList.sourceBoxes]
  have hReq:req.length=(Bitmap.mask r).length:=by simp [req,Recount.sourceRequests,Bitmap.mask_length]
  have hC := clock_bound u (2*O.length+2*C+2) D (Recount.sourceRow O (emptyGridBox : GridBox R N Z)) (Bitmap.mask r) weights req
    ts.length ((sourceRecords O weight D r ts).length-1) (by simp [weights,Recount.sourceRow]) hReq hCount
  simp only [Recount.sourceRow,List.length_map,Bitmap.mask_length,weights] at hC
  rw [hLen]
  exact hC.trans (priceBound_mono _ _ _ _ _ _ hB)
end SharpSparseBases.Algorithm.Binary.RoundFeedbackKernel
