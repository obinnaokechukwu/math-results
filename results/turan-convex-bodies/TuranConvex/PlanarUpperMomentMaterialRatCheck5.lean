module
public import TuranConvex.Interface
public import TuranConvex.PlanarUpperTangent
public import TuranConvex.PlanarUpperBinomial
import all TuranConvex.PlanarUpperSlope
import all TuranConvex.PlanarUpperTangent
import all TuranConvex.PlanarUpperBinomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support
import all TuranConvex.Interface

public import TuranConvex.PlanarUpperMomentMaterialBinding

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem bPrintedRatBounds_row5  :
    let row := planarUpperMomentRows (5 : Fin 6)
    let r := bRowBand (5 : Fin 6)
    let m := row.2.1
    let n := row.2.2
    (n : ℚ) / 10^9 < bFastLower r m ∧
      bFastLower r m + bMomentErrorQ (bK r) m < ((n : ℚ)+1)/10^9 := by
  decide +kernel

end TuranConvex
