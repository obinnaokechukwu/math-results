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
public import TuranConvex.PlanarUpperMomentMaterialPowerCheck0
public import TuranConvex.PlanarUpperMomentMaterialPowerCheck1
public import TuranConvex.PlanarUpperMomentMaterialPowerCheck2
public import TuranConvex.PlanarUpperMomentMaterialPowerCheck3

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

theorem bPowerCert_zero (i : Fin 4) : bPowerCert i 0 = [1] := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem bPowerCert_succ (i : Fin 4) (j : Fin 32) :
    bPowerCert i (j.val+1) =
      let (a,b,c,_) := bVInt i
      bAdvance a b c (bPowerCert i j.val) := by
  fin_cases i
  · exact bPowerCert_succ_panel0 j
  · exact bPowerCert_succ_panel1 j
  · exact bPowerCert_succ_panel2 j
  · exact bPowerCert_succ_panel3 j

theorem bPowerCert_eq (i : Fin 4) (j : ℕ) (hj : j < 33) :
    bPowerCert i j = bCoeffs i j := by
  induction j with
  | zero => exact bPowerCert_zero i
  | succ j ih =>
    have hj' : j < 32 := by omega
    have h := bPowerCert_succ i ⟨j,hj'⟩
    change bPowerCert i (j+1) = _ at h
    rw [h, ih (by omega : j < 33), bCoeffs]

end TuranConvex
