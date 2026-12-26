module
public import SharpSparseBases.AlgorithmMachineTwoDirectAllQueueCore
public import SharpSparseBases.AlgorithmMachineDirectPivotHostSource

/-! Full real generator from compact dense source and unary width:
sample trial enumeration, fixed singleton and finish, actual pivot
static setup, raw request generation and actual v=0 params, all pivot
trials, reverse queue assembly. No supplied trial list or table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
open Turing ConditionalTM2
open TwoSampleRowSource TwoDirectFeedback
variable {N r:ℕ}
local instance spEq:DecidableEq TwoDirectSamplePivot.Bank:=TwoDirectSamplePivot.bankEq
local instance aqEq:DecidableEq Bank:=TwoDirectAllQueue.bankEq
theorem pivot_expected (T:TwoTable N r N):
    DirectPivotHost.expected T=TrialList.queueWire (pivot T):=by
  unfold DirectPivotHost.expected pivot
  congr 1
  apply List.map_congr_left
  intro t ht
  exact source_payload t.box
theorem candidate_stage_actual (X S P w:ℕ) (T:TwoTable N r N) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 S P≤w) (hwpos:0<w) (hP:P<2^w)
    (hNX:N≤X) (hrX:r≤X) (hNP:N≤P) (hrP:r≤P) (hN:0<N) (hr:0<r):
    ∃ n≤TwoDirectSampleFixed.clockMax X+1+DirectPivotHost.hostClock N N r w (TwoFixedRow.table T).length P+1,
      Ticks (TM2.step TwoDirectSamplePivot.machine) n (TwoDirectSamplePivot.input T x w)
        (TwoDirectSamplePivot.output T x w (TrialList.queueWire (pivot T))):=by
  obtain ⟨n,hn,h1⟩:=TwoDirectSamplePivot.sample_stage X T x w hN hr hNX hrX
  obtain ⟨m,hm,h2⟩:=DirectPivotHost.encoded_source T S P w hw hwpos hP hNP hrP hNP hN hN
  rw [pivot_expected] at h2
  change m≤DirectPivotHost.hostClock N N r w (TwoFixedRow.table T).length P at hm
  exact ⟨n+(m+1),by omega,ticks_join h1 (TwoDirectSamplePivot.pivot_stage T x w _ m h2)⟩
def price (X P w:ℕ) (T:TwoTable N r N) (x:Fin N):ℕ:=
  TwoDirectSampleFixed.clockMax X+1+DirectPivotHost.hostClock N N r w (TwoFixedRow.table T).length P+1+
  TwoDirectQueue.price (sample T) (pivot T) (single T x)+1
theorem actual (X S P w:ℕ) (T:TwoTable N r N) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 S P≤w) (hwpos:0<w) (hP:P<2^w)
    (hNX:N≤X) (hrX:r≤X) (hNP:N≤P) (hrP:r≤P) (hN:0<N) (hr:0<r):
    ∃ n≤price X P w T x,
       Ticks (TM2.step machine) n (input T x w) (output T x w):=by
  obtain ⟨n,hn,h⟩:=candidate_stage_actual X S P w T x hw hwpos hP hNX hrX hNP hrP hN hr
  exact ⟨n+TwoDirectQueue.price (sample T) (pivot T) (single T x)+1,by unfold price;omega,
    by simpa [Nat.add_assoc] using ticks_join (candidates_stage T x w n h) (queue_stage T x w)⟩
theorem final_queue (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    (output T x w).stk (.inr TwoDirectQueue.outOwner)=TrialList.queueWire (single T x++pivot T++(sample T).reverse):=rfl
theorem final_row (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    (output T x w).stk (.inl rowOwner)=Bitmap.mask ({x}:Finset (Fin N)):=by rfl
theorem final_finish (T:TwoTable N r N) (x:Fin N) (w:ℕ):
    (output T x w).stk (.inl finishOwner)=Bitmap.mask (TwoFixedRowTrials.rowRanks T x).toFinset:=by rfl
end SharpSparseBases.Algorithm.Binary.TwoDirectAllQueue
