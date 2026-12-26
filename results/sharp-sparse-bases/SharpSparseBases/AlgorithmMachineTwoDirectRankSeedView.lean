module
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeed
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshAssemble
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open TwoDirectRoundHost TwoSampleRowSource TwoDirectFeedback
open SharpSparseBases.Algorithm
open TwoDirectScratchSeed (slots ready seed_keep)
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 500000
variable {N r:ℕ}
theorem seed_general (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (i:Fin 11):
    (TwoDirectRoundHost.input false T S x w emptyGridBox emptyGridBox false).stk (slots i)=
      ready (List.replicate x.val false) (List.replicate w false) (TwoDirectScratchSeed.route i):=by
  fin_cases i <;> rfl
theorem rank_at_host (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ)
    (j:TwoDirectRankFront.Bank) (h:(TwoResidualCandidates.route (rankSlot j)).isSome=false):
    (TwoDirectRoundHost.input false T S x w emptyGridBox emptyGridBox false).stk (hostSlot (rankSlot j))=
      (TwoDirectRankFront.initial (relabelTwo T S)).stk j:=by
  change (if (TwoResidualCandidates.route (rankSlot j)).isSome then [] else
    TwoResidualCandidates.before T S x w (rankSlot j))=_
  rw [h]
  rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
