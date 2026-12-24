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

import all TuranConvex.PlanarUpperMomentMaterialBinding
import all TuranConvex.PlanarUpperMomentMaterialRatCheck0
import all TuranConvex.PlanarUpperMomentMaterialRatCheck1
import all TuranConvex.PlanarUpperMomentMaterialRatCheck2
import all TuranConvex.PlanarUpperMomentMaterialRatCheck3
import all TuranConvex.PlanarUpperMomentMaterialRatCheck4
import all TuranConvex.PlanarUpperMomentMaterialRatCheck5

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem bPrintedRatBounds (i : Fin 6) :
    let row := planarUpperMomentRows i
    let r := bRowBand i
    let m := row.2.1
    let n := row.2.2
    (n : ℚ) / 10^9 < bFastLower r m ∧
      bFastLower r m + bMomentErrorQ (bK r) m < ((n : ℚ)+1)/10^9 := by
  fin_cases i
  · exact bPrintedRatBounds_row0
  · exact bPrintedRatBounds_row1
  · exact bPrintedRatBounds_row2
  · exact bPrintedRatBounds_row3
  · exact bPrintedRatBounds_row4
  · exact bPrintedRatBounds_row5


theorem planarUpper_moment_integrable (k m : ℕ) (hkm : m+1 < k) :
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (0 : ℝ)) volume := by
  exact planarUpper_moment_integrable_material k m hkm

theorem planarUpper_moment_enclosures (i : Fin 6) :
    let row := planarUpperMomentRows i
    let k := row.1
    let m := row.2.1
    let n := row.2.2
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (0 : ℝ)) volume ∧
      (n : ℝ) / 10^9 < planarUpperMoment k m ∧
      planarUpperMoment k m < ((n : ℝ)+1) / 10^9 := by
  let row := planarUpperMomentRows i
  let k := row.1
  let m := row.2.1
  let n := row.2.2
  change IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (0:ℝ)) volume ∧
    (n:ℝ)/10^9 < planarUpperMoment k m ∧ planarUpperMoment k m < ((n:ℝ)+1)/10^9
  have hk : 0 < k := by fin_cases i <;> decide
  have hK : k ≤ 6 := by fin_cases i <;> decide
  have hm : m+1 < k := by fin_cases i <;> decide
  have hRat : (n:ℚ)/10^9 < bFastLower (bRowBand i) m ∧
      bFastLower (bRowBand i) m + bMomentErrorQ (bK (bRowBand i)) m < ((n:ℚ)+1)/10^9 :=
    bPrintedRatBounds i
  rw [← bMomentLowerQ_eq_fast, bRowBand_eq i] at hRat
  change (n:ℚ)/10^9 < bMomentLowerQ k m ∧
    bMomentLowerQ k m+bMomentErrorQ k m < ((n:ℚ)+1)/10^9 at hRat
  have hrl : (n:ℝ)/10^9 < (bMomentLowerQ k m : ℝ) := by
    simpa using ((Rat.cast_lt (K := ℝ)).mpr hRat.1)
  have hru : ((bMomentLowerQ k m + bMomentErrorQ k m : ℚ) : ℝ) < ((n:ℝ)+1)/10^9 := by
    simpa using ((Rat.cast_lt (K := ℝ)).mpr hRat.2)
  obtain ⟨hl,hu⟩ := bMoment_actual_bounds k m hk hK hm
  exact ⟨planarUpper_moment_integrable k m hm, hrl.trans_le hl, hu.trans_lt hru⟩

end TuranConvex
