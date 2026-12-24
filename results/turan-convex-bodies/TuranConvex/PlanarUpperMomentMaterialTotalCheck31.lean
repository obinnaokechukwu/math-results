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

public import TuranConvex.PlanarUpperMomentMaterialTableAccess

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem bTotalCert_eq_panel3_band1 :
    bTotalCert 3 1 = bTotalCalc 3 (bK 1) := by
  decide +kernel

end TuranConvex
