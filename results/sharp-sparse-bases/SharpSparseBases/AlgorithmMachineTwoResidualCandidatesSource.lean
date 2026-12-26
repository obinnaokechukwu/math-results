module
public import SharpSparseBases.AlgorithmMachineTwoResidualCandidates

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualCandidates
open TwoSampleRowSource TwoDirectFeedback
variable {N r:ℕ}
def queueOwner:B:=.inr TwoDirectQueue.outOwner
def rowOwner:B:=.inl TwoDirectAllQueue.rowOwner
def finishOwner:B:=.inl TwoDirectAllQueue.finishOwner
theorem queue_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inr queueOwner)=TrialList.queueWire (TrialList.sourceBoxes (order N) (ts T x S)):=by
  change TrialList.queueWire (single (relabelTwo T S) x++pivot (relabelTwo T S)++(sample (relabelTwo T S)).reverse)=_
  rw [TwoDirectFeedback.queue_exact]
theorem row_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inr rowOwner)=Bitmap.mask (directFinish T x S).rows:=by rfl
theorem finish_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inr finishOwner)=Bitmap.mask (directFinish T x S).last:=by
  change Bitmap.mask (TwoFixedRowTrials.rowRanks (relabelTwo T S) x).toFinset=_
  rw [TwoFixedRowTrials.finish_mask]
theorem original_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inl .originalM)=original T:=by rfl
theorem residual_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inl TwoResidualPrepare.residual)=Bitmap.mask S:=by rfl
theorem dim_exact (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    (output T S x w).stk (.inl .dim)=List.replicate N false:=by rfl
end SharpSparseBases.Algorithm.Binary.TwoResidualCandidates
