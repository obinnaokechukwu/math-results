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
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck00
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck01
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck02
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck10
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck11
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck12
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck20
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck21
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck22
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck30
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck31
public import TuranConvex.PlanarUpperMomentMaterialTotalCheck32

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem bTotalCert_eq (i : Fin 4) (r : Fin 3) : bTotalCert i r = bTotalCalc i (bK r) := by
  fin_cases i <;> fin_cases r
  · exact bTotalCert_eq_panel0_band0
  · exact bTotalCert_eq_panel0_band1
  · exact bTotalCert_eq_panel0_band2
  · exact bTotalCert_eq_panel1_band0
  · exact bTotalCert_eq_panel1_band1
  · exact bTotalCert_eq_panel1_band2
  · exact bTotalCert_eq_panel2_band0
  · exact bTotalCert_eq_panel2_band1
  · exact bTotalCert_eq_panel2_band2
  · exact bTotalCert_eq_panel3_band0
  · exact bTotalCert_eq_panel3_band1
  · exact bTotalCert_eq_panel3_band2

end TuranConvex
