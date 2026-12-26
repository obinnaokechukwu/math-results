module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundRefreshData
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
open TwoSampleRowSource TwoDirectFeedback
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {N a b:ℕ}
theorem fixed_tail (T:TwoTable N a N) (U:TwoTable N b N) (x:Fin N) (j:TwoFixedRowHost.Bank):
    (TwoDirectSampleFixed.input T x).stk (.inr j)=(TwoDirectSampleFixed.input U x).stk (.inr j):=by
  simp only [TwoDirectSampleFixed.input,TwoDirectSampleFixed.cfg,TwoDirectSampleFixed.owners,
    TwoFixedRowHost.input,TwoFixedRowHost.cfg]
  cases j with
  | inl j=>cases j with
    | read j=>cases j with
      | packet j=>cases j <;> simp [TwoDirectSampleFixed.route,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,TwoTableRead.owners,CompactRecord.owners]
      | index=>rfl
    | set j=>cases j <;> rfl
    | _=>rfl
  | inr j=>cases j with
    | single j=>cases j with
      | emit j=>cases j <;> rfl
      | _=>rfl
    | finish j=>cases j with
      | set j=>cases j <;> rfl
      | _=>rfl
    | _=>rfl
theorem pivot_tail (T:TwoTable N a N) (U:TwoTable N b N) (x:Fin N) (w:ℕ) (j:DirectPivotHost.Bank):
    (TwoDirectSamplePivot.input T x w).stk (.inr j)=(TwoDirectSamplePivot.input U x w).stk (.inr j):=by
  simp only [TwoDirectSamplePivot.input,TwoDirectSamplePivot.cfg,TwoDirectSamplePivot.owners,TwoDirectSamplePivot.pivotWords]
  cases j with
  | token j=>cases j with
    | field i j=>cases j <;> rfl
  | request j=>cases j with
    | row j=>cases j with
      | packet j=>cases j <;> rfl
      | _=>rfl
    | _=>rfl
  | cycle j=>cases j with
    | static j=>cases j <;> rfl
    | _=>rfl
  | _=>rfl
theorem queue_tail (T:TwoTable N a N) (U:TwoTable N b N) (x:Fin N) (w:ℕ) (j:TwoDirectQueue.Bank):
    (TwoDirectAllQueue.input T x w).stk (.inr j)=(TwoDirectAllQueue.input U x w).stk (.inr j):=by
  simp only [TwoDirectAllQueue.input,TwoDirectAllQueue.cfg,TwoDirectAllQueue.owners,TwoDirectAllQueue.beforeQueue]
  cases j with
  | rev j=>cases j <;> rfl
  | _=>rfl
theorem fixed_tail_blank (T:TwoTable N a N) (x:Fin N) (j:TwoFixedRowHost.Bank) (hx:j≠.inl .x) (hs:j≠TwoDirectSampleFixed.singletonOwner):
    (TwoDirectSampleFixed.input T x).stk (.inr j)=[]:=by
  simp only [TwoDirectSampleFixed.input,TwoDirectSampleFixed.cfg,TwoDirectSampleFixed.owners,
    TwoFixedRowHost.input,TwoFixedRowHost.cfg]
  cases j with
  | inl j=>cases j with
    | read j=>cases j with
      | packet j=>cases j <;> simp [TwoDirectSampleFixed.route,TwoFixedRowHost.owners,TwoFixedRowHost.route,TwoFixedRowHost.rowWords,TwoFixedRow.owners,TwoTableRead.owners,CompactRecord.owners]
      | index=>rfl
    | set j=>cases j <;> rfl
    | x=>exact (hx rfl).elim
    | _=>rfl
  | inr j=>cases j with
    | single j=>cases j with
      | emit j=>cases j <;> first | rfl | exact (hs rfl).elim
      | _=>rfl
    | finish j=>cases j with
      | set j=>cases j <;> rfl
      | _=>rfl
    | _=>rfl
theorem pivot_tail_blank (T:TwoTable N a N) (x:Fin N) (w:ℕ) (j:DirectPivotHost.Bank) (hw:j≠.width):
    (TwoDirectSamplePivot.input T x w).stk (.inr j)=[]:=by
  simp only [TwoDirectSamplePivot.input,TwoDirectSamplePivot.cfg,TwoDirectSamplePivot.owners,TwoDirectSamplePivot.pivotWords]
  cases j with
  | token j=>cases j with
    | field i j=>cases j <;> rfl
  | request j=>cases j with
    | row j=>cases j with
      | packet j=>cases j <;> rfl
      | _=>first | rfl | exact (hw rfl).elim
    | _=>first | rfl | exact (hw rfl).elim
  | cycle j=>cases j with
    | static j=>cases j <;> rfl
    | _=>first | rfl | exact (hw rfl).elim
  | _=>first | rfl | exact (hw rfl).elim
theorem queue_tail_blank (T:TwoTable N a N) (x:Fin N) (w:ℕ) (j:TwoDirectQueue.Bank) (ho:j≠.rev .out):
    (TwoDirectAllQueue.input T x w).stk (.inr j)=[]:=by
  simp only [TwoDirectAllQueue.input,TwoDirectAllQueue.cfg,TwoDirectAllQueue.owners,TwoDirectAllQueue.beforeQueue]
  cases j with
  | rev j=>cases j <;> first | rfl | exact (ho rfl).elim
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundRefresh
