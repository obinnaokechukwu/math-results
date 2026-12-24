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

public import TuranConvex.PlanarUpperMomentMaterialSupport

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

def bPanelLeft (i : Fin 4) : ℚ := ![0,1,3/2,5/2] i
def bPanelRight (i : Fin 4) : ℚ := ![1,3/2,5/2,3] i

noncomputable def bPanelH (i : Fin 4) : Polynomial ℚ :=
  ![1,
    Polynomial.C (5/4) - Polynomial.C (1/2)*Polynomial.X + Polynomial.C (1/4)*Polynomial.X^2,
    Polynomial.C (11/16) + Polynomial.C (1/4)*Polynomial.X,
    Polynomial.C (9/4) - Polynomial.X + Polynomial.C (1/4)*Polynomial.X^2] i

noncomputable def bPanelV (i : Fin 4) : Polynomial ℚ :=
  1 - Polynomial.C (2/3)*bPanelH i

noncomputable def bPanelPartial (i : Fin 4) (k m : ℕ) : Polynomial ℚ :=
  Polynomial.X^m * Polynomial.C ((2/3 : ℚ)^k) *
    ∑ j ∈ Finset.range 33, Polynomial.C ((k+j-1).choose j : ℚ) * bPanelV i^j

noncomputable def bPolyIntegral (p : Polynomial ℚ) (l r : ℚ) : ℚ :=
  p.sum (fun n a ↦ a * (r^(n+1)-l^(n+1)) / ((n+1 : ℕ) : ℚ))

noncomputable def bPanelQuad (i : Fin 4) (k m : ℕ) : ℚ :=
  bPolyIntegral (bPanelPartial i k m) (bPanelLeft i) (bPanelRight i)

theorem bPanelLeft_nonneg (i : Fin 4) : (0 : ℝ) ≤ (bPanelLeft i : ℝ) := by
  fin_cases i <;> norm_num [bPanelLeft]

theorem bPanelRight_le (i : Fin 4) : (bPanelRight i : ℝ) ≤ 3 := by
  fin_cases i <;> norm_num [bPanelRight]

theorem bPanelOrder (i : Fin 4) : (bPanelLeft i : ℝ) ≤ (bPanelRight i : ℝ) := by
  fin_cases i <;> norm_num [bPanelLeft, bPanelRight]

theorem bPanel_eval_h (i : Fin 4) {s : ℝ}
    (hs : s ∈ Set.Icc (bPanelLeft i : ℝ) (bPanelRight i : ℝ)) :
    (bPanelH i).eval₂ (algebraMap ℚ ℝ) s = planarStarSlopeSupport s := by
  fin_cases i
  · have hr : s ≤ (1:ℝ) := by simpa [bPanelRight] using hs.2
    rw [planarStarSlopeSupport, ite_eq_left hr]
    norm_num [bPanelH]
  · have hl : (1:ℝ) ≤ s := by simpa [bPanelLeft] using hs.1
    have hr : s ≤ (3/2:ℝ) := by simpa [bPanelRight] using hs.2
    by_cases he : s ≤ (1:ℝ)
    · have eq : s = 1 := le_antisymm he hl
      subst s
      norm_num [bPanelH, planarStarSlopeSupport]
    · rw [planarStarSlopeSupport, ite_eq_right he, ite_eq_left hr]
      norm_num [bPanelH, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
      ring
  · have hl : (3/2:ℝ) ≤ s := by simpa [bPanelLeft] using hs.1
    have hr : s ≤ (5/2:ℝ) := by simpa [bPanelRight] using hs.2
    by_cases he : s ≤ (3/2:ℝ)
    · have eq : s = 3/2 := le_antisymm he hl
      subst s
      norm_num [bPanelH, planarStarSlopeSupport, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    · rw [planarStarSlopeSupport, ite_eq_right (by linarith : ¬s ≤ 1),
        ite_eq_right he, ite_eq_left hr]
      norm_num [bPanelH, Polynomial.eval₂_add, Polynomial.eval₂_mul]
      ring
  · have hl : (5/2:ℝ) ≤ s := by simpa [bPanelLeft] using hs.1
    have hr : s ≤ (3:ℝ) := by simpa [bPanelRight] using hs.2
    by_cases he : s ≤ (5/2:ℝ)
    · have eq : s = 5/2 := le_antisymm he hl
      subst s
      norm_num [bPanelH, planarStarSlopeSupport, Polynomial.eval₂_add, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow]
    · rw [planarStarSlopeSupport, ite_eq_right (by linarith : ¬s ≤ 1),
        ite_eq_right (by linarith : ¬s ≤ 3/2), ite_eq_right he, ite_eq_left hr]
      norm_num [bPanelH, Polynomial.eval₂_add, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow]
      ring

theorem bPanel_eval_partial (i : Fin 4) (k m : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (bPanelLeft i : ℝ) (bPanelRight i : ℝ)) :
    (bPanelPartial i k m).eval₂ (algebraMap ℚ ℝ) s =
      s^m * (2/3 : ℝ)^k *
        planarUpperBinomialPartial k (1-(2/3 : ℝ)*planarStarSlopeSupport s) := by
  simp [bPanelPartial, bPanelV, planarUpperBinomialPartial, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_sub, bPanel_eval_h i hs]

theorem bPolyIntegral_eq (p : Polynomial ℚ) (l r : ℚ) :
    (∫ s in (l:ℝ)..(r:ℝ), p.eval₂ (algebraMap ℚ ℝ) s) = (bPolyIntegral p l r : ℝ) := by
  have he : (fun s : ℝ ↦ p.eval₂ (algebraMap ℚ ℝ) s) =
      fun s : ℝ ↦ ∑ n ∈ p.support, (p.coeff n : ℝ)*s^n := by
    funext s
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    simp [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  rw [he, intervalIntegral.integral_finsetSum]
  · simp [bPolyIntegral, Polynomial.sum, intervalIntegral.integral_const_mul, integral_pow,
      div_eq_mul_inv, mul_assoc]
  · intro n hn
    exact ((continuous_const.mul (continuous_id.pow n))).intervalIntegrable _ _

theorem bIntervalIntegrable_moment (k m : ℕ) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 3) (hlr : l ≤ r) :
    IntervalIntegrable (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) volume l r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mpr
    ((bMoment_integrableOn_finite k m).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hl hr)))

theorem bPanelQuad_bounds (i : Fin 4) (k m : ℕ) (hk : 0 < k) (hK : k ≤ 6) :
    let l := (bPanelLeft i : ℝ)
    let r := (bPanelRight i : ℝ)
    let J := ∫ s in l..r, s^m/(planarStarSlopeSupport s)^k
    (bPanelQuad i k m : ℝ) ≤ J ∧
    J ≤ (bPanelQuad i k m : ℝ) +
      ((2/3 : ℝ)^k * planarUpperBinomialRemainder k) *
        ((r^(m+1)-l^(m+1))/((m+1 : ℕ) : ℝ)) := by
  dsimp only
  let l := (bPanelLeft i : ℝ)
  let r := (bPanelRight i : ℝ)
  let f := fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k
  let P := fun s : ℝ ↦ (bPanelPartial i k m).eval₂ (algebraMap ℚ ℝ) s
  let β := (2/3 : ℝ)^k
  let e := β*planarUpperBinomialRemainder k
  change (bPanelQuad i k m : ℝ) ≤ (∫ s in l..r, f s) ∧
    (∫ s in l..r, f s) ≤ (bPanelQuad i k m : ℝ) + e*((r^(m+1)-l^(m+1))/((m+1 : ℕ) : ℝ))
  have hgl : ∀ s ∈ Set.Icc l r, P s ≤ f s ∧ f s ≤ P s + e*s^m := by
    intro s hs
    have hs0 : 0 ≤ s := (bPanelLeft_nonneg i).trans hs.1
    have hs3 : s ≤ 3 := hs.2.trans (bPanelRight_le i)
    obtain ⟨hlo,hup⟩ := bMomentSupport_bounds ⟨hs0,hs3⟩
    let v := 1-(2/3:ℝ)*planarStarSlopeSupport s
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hv' : v ≤ 1/3 := by dsimp [v]; linarith
    obtain ⟨hb0,hb1⟩ := planarUpper_binomial_interval k hk hK v hv hv'
    have hform : planarStarSlopeSupport s = (3/2:ℝ)*(1-v) := by dsimp [v]; ring
    have hh : ((planarStarSlopeSupport s)^k)⁻¹ = β * ((1-v)^k)⁻¹ := by
      rw [hform, mul_pow, mul_inv, ← inv_pow]
      norm_num [β]
    have hPs : P s = s^m * β * planarUpperBinomialPartial k v := bPanel_eval_partial i k m hs
    have hfs : f s = (s^m*β)*((1-v)^k)⁻¹ := by
      dsimp only [f]
      rw [div_eq_mul_inv, hh, mul_assoc]
    have hn : 0 ≤ s^m*β := mul_nonneg (pow_nonneg hs0 _) (by dsimp [β]; positivity)
    constructor
    · rw [hPs, hfs]
      exact mul_le_mul_of_nonneg_left hb0 hn
    · rw [hPs, hfs]
      exact (mul_le_mul_of_nonneg_left hb1 hn).trans_eq (by dsimp [e]; ring)
  have hPr : IntervalIntegrable P volume l r :=
    ((bPanelPartial i k m).continuous_eval₂ (algebraMap ℚ ℝ)).intervalIntegrable _ _
  have heI : IntervalIntegrable (fun s : ℝ ↦ e*s^m) volume l r :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  have hfI : IntervalIntegrable f volume l r :=
    bIntervalIntegrable_moment k m (bPanelLeft_nonneg i) (bPanelRight_le i) (bPanelOrder i)
  have hPint : (∫ s in l..r, P s) = (bPanelQuad i k m : ℝ) := bPolyIntegral_eq _ _ _
  have heInt : (∫ s : ℝ in l..r, e*s^m) = e*((r^(m+1)-l^(m+1))/((m+1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    rfl
  constructor
  · rw [← hPint]
    exact intervalIntegral.integral_mono_on (bPanelOrder i) hPr hfI (fun s hs ↦ (hgl s hs).1)
  · have h := intervalIntegral.integral_mono_on (bPanelOrder i) hfI (hPr.add heI)
      (fun s hs ↦ (hgl s hs).2)
    change (∫ s in l..r, f s) ≤ ∫ s in l..r, P s + e*s^m at h
    rwa [intervalIntegral.integral_add hPr heI, hPint, heInt] at h

end TuranConvex
