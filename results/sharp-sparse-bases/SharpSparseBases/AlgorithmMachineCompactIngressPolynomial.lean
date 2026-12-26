module
public import SharpSparseBases.AlgorithmMachineCompactIngressWidth
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngress
open Polynomial
noncomputable def widthPoly (h:ℕ):Polynomial ℕ:=
  let s:=X
  let x:=(s+1)^(2*h)
  let j:=x*(1+x*x*x*x)
  let k:=x*x*x
  let term:=j+k
  let sw:=j*(x+x+1+x*(x+4)+2)+k*(1+x*(x+4)+2)+x+x+3+x*x
  let weighted:=term*sw+(x*(x+4)+1)+term+1+1+(x+2)+9*(x+1)+(2*x+2)+4+4*(x+1)^2+x+term
  let two:=8*(s^4+2)^3
  let d:=h-2
  let a:=8*h
  let u:=(s+1)^(2*(d+2)+d+1)
  let jobs:=C (d+2)*u^(3*a+5)
  let loc:=C (2*(a+1)*d+1)*u^(a+2)
  let grid:=(jobs+1)*loc+jobs+2+2
  let pivot:=C (d+2)*s+1+x*x+5*x+C d+20
  2*(8*(weighted+two+grid+pivot+C h*x+s+8)+16)+1

theorem widthPoly_eval (h S:ℕ):
    (widthPoly h).eval S=2*RawArithmeticBudget.P_common h S+1:=by
  unfold widthPoly RawArithmeticBudget.P_common RawArithmeticBudget.baseBudget
    RawArithmeticBudget.weightedBudget WeightedWidthMajorant.P_weighted WeightedWidthMajorant.scale
    WeightedWidthMajorant.X RawArgmax.integerScalar PrefixSelect.integerCandidateWidth
    clearedWidth RawScoreLoop.integerWidth RawArgmax.termCount signedTermWidth Jmean_width Kmean_width
    RawArithmeticBudget.twoBudget TwoWidthMajorant.P_h2 TwoWidthMajorant.base
    RawArithmeticBudget.gridBudget GridJobs.gridRawWord GridJobs.rawGridBound GridJobs.gridJobMajorant
    GridJobs.gridLocalWidth GridJobs.scoreWidth RawArithmeticBudget.pivotBudget AxisCompactWidth.pivotWidth
    AxisSelectedWeight.sourceWidth RawArithmeticBudget.X
  simp
end SharpSparseBases.Algorithm.Binary.CompactIngress
