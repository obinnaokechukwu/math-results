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

public import TuranConvex.PlanarUpperMomentMaterialListCore
public import TuranConvex.PlanarUpperMomentMaterialTable0
public import TuranConvex.PlanarUpperMomentMaterialTable1
public import TuranConvex.PlanarUpperMomentMaterialTable2
public import TuranConvex.PlanarUpperMomentMaterialTable3

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

def bPowerTable (i : Fin 4) : List (List ℤ) :=
  ![bPowerTable0,bPowerTable1,bPowerTable2,bPowerTable3] i

def bTotalTable (i : Fin 4) : List (List ℤ) :=
  ![bTotalTable0,bTotalTable1,bTotalTable2,bTotalTable3] i

def bPowerCert (i : Fin 4) (j : ℕ) : List ℤ := ((bPowerTable i)[j]?).getD []

def bK (r : Fin 3) : ℕ := ![2,4,6] r
def bTotalCert (i : Fin 4) (r : Fin 3) := ((bTotalTable i)[r.val]?).getD []

def bTotalCalc (i : Fin 4) (k : ℕ) : List ℤ :=
  (List.range 65).map fun n ↦
    bListSum 33 (fun j ↦ ((k+j-1).choose j : ℤ) * ((bVInt i).2.2.2 : ℤ)^(32-j) *
      bListAt (bPowerCert i j) n)

end TuranConvex
