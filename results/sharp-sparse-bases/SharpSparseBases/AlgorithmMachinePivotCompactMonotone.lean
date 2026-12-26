module
public import SharpSparseBases.AlgorithmMachinePivotAllCompact
public import SharpSparseBases.AlgorithmMachineAdaptiveCompactClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
set_option maxHeartbeats 4000000 in
theorem wordsP_mono (d P w Q P' w' Q':ℕ) (hp:P≤P') (hw:w≤w') (hq:Q≤Q'):
 wordsP d P w Q≤wordsP d P' w' Q':=by
 unfold wordsP wordLimit weightsP tailP jobsP stepSize labelsP
 gcongr
theorem inputP_mono (d P w Q P' w' Q':ℕ) (hp:P≤P') (hw:w≤w') (hq:Q≤Q'):
 inputP d P w Q≤ inputP d P' w' Q':=by
 unfold inputP
 apply Nat.add_le_add (wordsP_mono d P w Q P' w' Q' hp hw hq)
 unfold paramsP jobsP recordBudget
 gcongr
set_option maxHeartbeats 4000000 in
theorem rawBudgetP_mono (d P w L Q P' w' L' Q':ℕ) (hp:P≤P') (hw:w≤w') (hL:L≤L') (hq:Q≤Q'):
 rawBudgetP d P w L Q≤rawBudgetP d P' w' L' Q':=by
 unfold rawBudgetP rawBudgetAux staticP classScalar GridClassProvisionLink.classP GridClassProvisionLink.classOneP GridClassProvisionLink.trialP
   CandidateBuild.totalClock CandidateBuild.clock CandidateBuild.zeroClock WeightScan.clock MaskCount.clock RecordEmit.clock LevelMatch.clock SingleMaskEnum.oneClock
   PivotDensePrepared.densePriceP PivotDensePrepared.passP PivotDensePrepared.markP PivotIntersectionScan.pairClockBound PivotRowLoop.rowClock BucketScan.stageClock
   PivotRoundLoop.roundBound PivotRoundLoop.preBound PivotRoundLoop.countBound PivotRoundLoop.covBound PivotCoverageLoop.stagePrice
 dsimp only [LevelMatch.clock,WeightScan.clock]
 gcongr
theorem cycleBudget_full_mono (d P L U T M P' L' U' T' M':ℕ) (hp:P≤P') (hL:L≤L') (hU:U≤U') (hT:T≤T') (hM:M≤M'):
 cycleBudget d P L U T M≤cycleBudget d P' L' U' T' M':=by
 unfold cycleBudget decodeBudget
 dsimp only;gcongr
theorem compactClock_mono (d P w Q P' w' Q':ℕ) (hp:P≤P') (hw:w≤w') (hq:Q≤Q'):
 compactClock d P w Q≤compactClock d P' w' Q':=by
 unfold compactClock loopP
 have hL:=wordsP_mono d P w Q P' w' Q' hp hw hq
 have hU:=inputP_mono d P w Q P' w' Q' hp hw hq
 have hM:=rawBudgetP_mono d P w (wordsP d P w Q) Q P' w' (wordsP d P' w' Q') Q' hp hw hL hq
 have hT:tailP d P≤tailP d P':=by unfold tailP jobsP stepSize labelsP;gcongr
 have hJ:jobsP d P≤jobsP d P':=by unfold jobsP;gcongr
 exact Nat.add_le_add_right (Nat.mul_le_mul hJ (cycleBudget_full_mono d P (wordsP d P w Q) (inputP d P w Q) (tailP d P) _
  P' (wordsP d P' w' Q') (inputP d P' w' Q') (tailP d P') _ hp hL hU hT hM)) 2
def augmentedP (d S:ℕ):ℕ:=AdaptiveRationalHost.ambientBound d S
def augmentedW (d S:ℕ):ℕ:=2*AdaptiveRationalHost.upperWidth d S+1
def augmentedQ (d S:ℕ):ℕ:=AdaptiveRationalHost.paddedBound d S*((d+2)*AdaptiveRationalHost.ambientBound d S+2)
def augmentedClock (d S:ℕ):ℕ:=compactClock d (augmentedP d S) (augmentedW d S) (augmentedQ d S)
theorem augmented_clock_le (d S P w Q:ℕ) (hP:P≤augmentedP d S) (hW:w≤augmentedW d S) (hQ:Q≤augmentedQ d S):
 compactClock d P w Q≤ augmentedClock d S:=compactClock_mono d P w Q _ _ _ hP hW hQ
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
