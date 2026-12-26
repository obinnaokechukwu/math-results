module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostSource
public import SharpSparseBases.AlgorithmMachineAdaptiveCompactClock
public import SharpSparseBases.AlgorithmMachineDirectRequestBound

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
open TwoSampleRowSource TwoDirectFeedback
variable {N r:ℕ}
def countMax (X:ℕ):ℕ:=X^3+X^2+X
theorem trial_count (X:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N)
    (hN:N≤X) (hr:r≤X):(ts T x S).length≤countMax X:=by
  have hS:S.card≤r:=by simpa using Finset.card_le_univ S
  let U:=relabelTwo T S
  have h1:=TwoDirectAllQueue.sample_count U
  have h2:=TwoDirectAllQueue.pivot_count U
  have h3:=TwoDirectAllQueue.single_count U x
  have h1':(directSampleTrials U).length≤X^3:=by
    unfold sample at h1
    rw [List.length_map] at h1
    exact h1.trans (by gcongr;exact hS.trans hr)
  have h2':(directPivotTrials U).length≤X^2:=by
    unfold pivot at h2
    simp only [List.length_map,List.length_reverse] at h2
    exact h2.trans (by rw [pow_two];gcongr)
  have h3':(directSingleTrials U x).length≤X:=by
    unfold single at h3
    simp only [List.length_map,List.length_reverse] at h3
    rw [h3];exact hS.trans hr
  dsimp only [U] at h1' h2' h3'
  unfold ts directResidualTrials directTrials countMax
  simp only [List.length_map,List.length_append]
  omega
def feedbackMax (X:ℕ):ℕ:=
  let u:=width X X
  RoundFeedbackKernel.priceBound u (6*X+2) (2*X) X (DirectRequestLoop.requestSize X) ((2*X)*(2*(2*u+1)+1)) (countMax X)
theorem feedback_bound (X:ℕ) (T:TwoTable N r N) (x:Fin N) (S:Finset (Fin r)) (hN:N≤X) (hr:r≤X):
    feedbackPrice T x S≤feedbackMax X:=by
  unfold feedbackPrice feedbackMax
  dsimp only
  apply AdaptiveRationalHost.bound_mono
  · unfold width;omega
  · rw [order_length];omega
  · rw [order_length];omega
  · exact hr
  · exact DirectRequestLoop.request_bound T X hN hr hN
  · rw [WeightScan.rawWeights_length,List.length_map,order_length]
    have hu:width N r≤width X X:=by unfold width;omega
    exact Nat.mul_le_mul (by omega) (by omega)
  · exact trial_count X T S x hN hr
theorem residual_bound (N r X:ℕ) (hN:N≤X) (hr:r≤X):
    TwoResidualPrepare.price N r≤TwoResidualPrepare.price X X:=by
  unfold TwoResidualPrepare.price TwoResidualMatrix.rowPrice
  gcongr
def clockMax (X w:ℕ):ℕ:=TwoResidualPrepare.price X X+TwoDirectAllQueue.clockMax X w+1+
  TwoCompletionLedger.price (2*X) X X (2*X)+feedbackMax X+1
theorem clock_le (X w:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (hN:N≤X) (hr:r≤X):
    price X w T S x≤clockMax X w:=by
  have h1:=residual_bound N r X hN hr
  have hS:S.card≤r:=by simpa using Finset.card_le_univ S
  have h2:=TwoDirectAllQueue.clock_le X w (relabelTwo T S) x hN (hS.trans hr)
  have h3:=feedback_bound X T x S hN hr
  have h4:TwoCompletionLedger.price (2*N) N N (2*N)≤TwoCompletionLedger.price (2*X) X X (2*X):=by unfold TwoCompletionLedger.price;gcongr
  unfold price clockMax;omega
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
