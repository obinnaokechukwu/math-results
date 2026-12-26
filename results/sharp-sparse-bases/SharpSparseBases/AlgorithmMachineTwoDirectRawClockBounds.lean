module
public import SharpSparseBases.AlgorithmMachineTwoDirectPreparedOuter
public import SharpSparseBases.AlgorithmMachineTwoOriginalPivotWidthTape
public import SharpSparseBases.AlgorithmMachineSampleGroupPricePolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRawClockBounds
open SampleGroupAttempt
noncomputable section
def width (X:ℕ):ℕ:=X*X+5*X+21
def V (X:ℕ):ℕ:=TwoDirectRoundHost.inputMax X (width X)
def seedClock (X:ℕ):ℕ:=11*(2*(X+width X+3)+4)+4
def clockP (X:ℕ):ℕ:=TwoOriginalPivotWidth.clockP X+seedClock X+1+
  TwoDirectPreparedOuter.clockMax X (width X) (V X)+1
def inputP (X:ℕ):ℕ:=TwoOriginalPivotWidth.inputP X
def ordinaryClock (X:ℕ):ℕ:=clockP X*(1+9*(2*(inputP X+9*clockP X)+3))
set_option maxHeartbeats 6000000 in
theorem clock_poly:Poly1 clockP:=by sample_poly
set_option maxHeartbeats 6000000 in
theorem input_poly:Poly1 inputP:=by sample_poly
theorem ordinary_poly:Poly1 ordinaryClock:=by
  unfold ordinaryClock
  exact p_mul clock_poly (p_add (p_const 1)
    (p_mul (p_const 9) (p_add (p_mul (p_const 2) (p_add input_poly (p_mul (p_const 9) clock_poly))) (p_const 3))))
end
end SharpSparseBases.Algorithm.Binary.TwoDirectRawClockBounds
