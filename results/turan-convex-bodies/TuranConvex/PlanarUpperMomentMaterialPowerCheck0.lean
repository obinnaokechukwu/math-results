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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bPowerCert_succ_panel0 (j : Fin 32) :
    bPowerCert 0 (j.val+1) =
      let (a,b,c,_) := bVInt 0
      bAdvance a b c (bPowerCert 0 j.val) := by
  revert j
  decide +kernel

end TuranConvex
