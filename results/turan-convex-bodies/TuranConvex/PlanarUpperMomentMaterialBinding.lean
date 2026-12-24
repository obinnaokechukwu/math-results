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

public import TuranConvex.PlanarUpperMomentMaterialPowerJoin
public import TuranConvex.PlanarUpperMomentMaterialTotalJoin
public import TuranConvex.PlanarUpperMomentMaterialBounds

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

theorem bCoeffs_length (i : Fin 4) (j : ℕ) : (bCoeffs i j).length = 2*j+1 := by
  induction j with
  | zero => simp [bCoeffs]
  | succ j ih =>
    rcases h : bVInt i with ⟨a,b,c,d⟩
    simp [bCoeffs, h, bAdvance, ih]
    omega

theorem bTotalCalc_at (i : Fin 4) (k n : ℕ) (hn : n < 65) :
    bListAt (bTotalCalc i k) n =
      ∑ j ∈ Finset.range 33, ((k+j-1).choose j : ℤ) * ((bVInt i).2.2.2 : ℤ)^(32-j) *
        bListAt (bPowerCert i j) n := by
  unfold bListAt bTotalCalc
  rw [List.getElem?_map, List.getElem?_range hn]
  exact bListSum_eq 33 _

theorem bListPoly_total (i : Fin 4) (k : ℕ) :
    bListPoly (bTotalCalc i k) =
      ∑ j ∈ Finset.range 33, Polynomial.C
        (((k+j-1).choose j : ℚ) * ((bVInt i).2.2.2 : ℚ)^(32-j)) * (bIntPoly i)^j := by
  ext n
  rw [bListPoly_coeff, Polynomial.finsetSum_coeff]
  have hs : (∑ j ∈ Finset.range 33, (Polynomial.C
        (((k+j-1).choose j : ℚ) * ((bVInt i).2.2.2 : ℚ)^(32-j)) * (bIntPoly i)^j).coeff n) =
      ∑ j ∈ Finset.range 33, ((k+j-1).choose j : ℚ) * ((bVInt i).2.2.2 : ℚ)^(32-j) *
        (bListAt (bPowerCert i j) n : ℚ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.coeff_C_mul, ← bListPoly_coeffs i j, ← bPowerCert_eq i j (Finset.mem_range.mp hj),
      bListPoly_coeff]
  rw [hs]
  by_cases hn : n < 65
  · rw [bTotalCalc_at i k n hn]
    push_cast
    rfl
  · have hn' : 65 ≤ n := le_of_not_gt hn
    rw [bListAt_zero (show (bTotalCalc i k).length ≤ n by simpa [bTotalCalc] using hn'), Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hz : (bPowerCert i j).length ≤ n := by
      rw [bPowerCert_eq i j hj', bCoeffs_length]
      omega
    rw [bListAt_zero hz, Int.cast_zero, mul_zero]

theorem bVInt_denom_pos (i : Fin 4) : (0:ℝ) < ((bVInt i).2.2.2 : ℝ) := by
  fin_cases i <;> norm_num [bVInt]

theorem bPanelV_eval (i : Fin 4) (s : ℝ) :
    (bPanelV i).eval₂ (algebraMap ℚ ℝ) s =
      (((bVInt i).2.2.2 : ℝ))⁻¹ * (bIntPoly i).eval₂ (algebraMap ℚ ℝ) s := by
  fin_cases i <;>
    norm_num [bPanelV, bPanelH, bVInt, bIntPoly, Polynomial.eval₂_mul, Polynomial.eval₂_add,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow] <;> ring

theorem bPartial_eval_from_total (i : Fin 4) (k m : ℕ) (s : ℝ) :
    (bPanelPartial i k m).eval₂ (algebraMap ℚ ℝ) s =
      ((2/3 : ℝ)^k / ((bVInt i).2.2.2 : ℝ)^32) *
        (s^m * (bListPoly (bTotalCalc i k)).eval₂ (algebraMap ℚ ℝ) s) := by
  let q := ((bVInt i).2.2.2 : ℝ)
  let y := (bIntPoly i).eval₂ (algebraMap ℚ ℝ) s
  have hq : 0 < q := bVInt_denom_pos i
  have hterm (j : ℕ) (hj : j < 33) :
      ((bPanelV i).eval₂ (algebraMap ℚ ℝ) s)^j = (q^32)⁻¹ * (q^(32-j)*y^j) := by
    rw [bPanelV_eval]
    change (q⁻¹ * y)^j = _
    rw [mul_pow, inv_pow]
    have hpow : q ^ 32 = q^j * q^(32-j) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    field_simp [pow_ne_zero _ hq.ne']
  have hβ : algebraMap ℚ ℝ ((2/3:ℚ)^k) = (2/3:ℝ)^k := by
    change (((2/3:ℚ)^k : ℚ) : ℝ) = _
    norm_num [Rat.cast_pow, Rat.cast_div]
  rw [bListPoly_total]
  simp only [bPanelPartial, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, Polynomial.eval₂_finsetSum, hβ]
  push_cast
  change s^m*(2/3:ℝ)^k * (∑ j ∈ Finset.range 33,
      ((k+j-1).choose j : ℝ) * ((bPanelV i).eval₂ (algebraMap ℚ ℝ) s)^j) =
    ((2/3:ℝ)^k/q^32) * (s^m * ∑ j ∈ Finset.range 33,
      ((k+j-1).choose j : ℝ)*q^(32-j)*y^j)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hterm j (Finset.mem_range.mp hj), div_eq_mul_inv]
  ring

theorem bListPrimitive_integral (u : List ℤ) (m : ℕ) (l r : ℚ) :
    (∫ s in (l:ℝ)..(r:ℝ), s^m * (bListPoly u).eval₂ (algebraMap ℚ ℝ) s) =
      (bListPrimitive u m l r : ℝ) := by
  have he (s : ℝ) : s^m * (bListPoly u).eval₂ (algebraMap ℚ ℝ) s =
      ∑ n ∈ Finset.range u.length, (bListAt u n : ℝ) * s^(m+n) := by
    simp only [bListPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [pow_add, map_intCast]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp [bListPrimitive, bListSum_eq, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv, mul_assoc]
  · intro n hn
    exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _

def bFastQuad (i : Fin 4) (r : Fin 3) (m : ℕ) : ℚ :=
  (((2/3:ℚ)^(bK r)) / ((bVInt i).2.2.2 : ℚ)^32) *
    bListPrimitive (bTotalCert i r) m (bPanelLeft i) (bPanelRight i)

theorem bPanelQuad_eq_fast (i : Fin 4) (r : Fin 3) (m : ℕ) :
    bPanelQuad i (bK r) m = bFastQuad i r m := by
  apply Rat.cast_injective (α := ℝ)
  unfold bPanelQuad
  rw [← bPolyIntegral_eq]
  simp_rw [bPartial_eval_from_total]
  rw [intervalIntegral.integral_const_mul, bListPrimitive_integral, ← bTotalCert_eq i r]
  unfold bFastQuad
  push_cast
  rfl

def bRowBand (i : Fin 6) : Fin 3 := ![0,1,1,2,2,2] i

theorem bRowBand_eq (i : Fin 6) : bK (bRowBand i) = (planarUpperMomentRows i).1 := by
  fin_cases i <;> rfl

def bFastLower (r : Fin 3) (m : ℕ) : ℚ :=
  bMomentTailQ (bK r) m + (bFastQuad 0 r m + bFastQuad 1 r m + bFastQuad 2 r m + bFastQuad 3 r m)

theorem bMomentLowerQ_eq_fast (r : Fin 3) (m : ℕ) :
    bMomentLowerQ (bK r) m = bFastLower r m := by
  simp only [bMomentLowerQ, bFastLower, bPanelQuad_eq_fast, Fin.sum_univ_four]

end TuranConvex
