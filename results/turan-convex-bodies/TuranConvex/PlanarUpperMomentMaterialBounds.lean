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
public import TuranConvex.PlanarUpperMomentMaterialPanel

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

def bMomentTailQ (k m : ℕ) : ℚ :=
  (2:ℚ)^k/((3:ℚ)^(k-m-1) * ((k-m-1:ℕ):ℚ))

noncomputable def bMomentLowerQ (k m : ℕ) : ℚ :=
  bMomentTailQ k m + ∑ i : Fin 4, bPanelQuad i k m

noncomputable def bMomentErrorQ (k m : ℕ) : ℚ :=
  ((2/3:ℚ)^k * (((k+32).choose 33 : ℕ) : ℚ) * (1/3:ℚ)^33 /
    (1-((k:ℚ)+33)/102)) * (3:ℚ)^(m+1) / ((m+1:ℕ):ℚ)

theorem bMomentErrorQ_cast (k m : ℕ) :
    (bMomentErrorQ k m : ℝ) = ((2/3:ℝ)^k * planarUpperBinomialRemainder k) *
      ((3:ℝ)^(m+1) / ((m+1:ℕ):ℝ)) := by
  unfold bMomentErrorQ planarUpperBinomialRemainder
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem bMoment_integral_panel_sum (k m : ℕ) :
    (∑ i : Fin 4, ∫ s in (bPanelLeft i : ℝ)..(bPanelRight i : ℝ),
      s^m/(planarStarSlopeSupport s)^k) =
    ∫ s : ℝ in (0:ℝ)..3, s^m/(planarStarSlopeSupport s)^k := by
  let f := fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k
  have hf01 : IntervalIntegrable f volume 0 1 := bIntervalIntegrable_moment k m (by norm_num) (by norm_num) (by norm_num)
  have hf12 : IntervalIntegrable f volume 1 (3/2) := bIntervalIntegrable_moment k m (by norm_num) (by norm_num) (by norm_num)
  have hf23 : IntervalIntegrable f volume (3/2) (5/2) := bIntervalIntegrable_moment k m (by norm_num) (by norm_num) (by norm_num)
  have hf34 : IntervalIntegrable f volume (5/2) 3 := bIntervalIntegrable_moment k m (by norm_num) (by norm_num) (by norm_num)
  change (∑ i : Fin 4, ∫ s in (bPanelLeft i : ℝ)..(bPanelRight i : ℝ), f s) = _
  norm_num [Fin.sum_univ_four, bPanelLeft, bPanelRight]
  rw [intervalIntegral.integral_add_adjacent_intervals hf01 hf12,
    intervalIntegral.integral_add_adjacent_intervals (hf01.trans hf12) hf23,
    intervalIntegral.integral_add_adjacent_intervals ((hf01.trans hf12).trans hf23) hf34]

theorem bMoment_actual_bounds (k m : ℕ) (hk : 0 < k) (hK : k ≤ 6) (hm : m+1 < k) :
    (bMomentLowerQ k m : ℝ) ≤ planarUpperMoment k m ∧
      planarUpperMoment k m ≤ ((bMomentLowerQ k m + bMomentErrorQ k m : ℚ) : ℝ) := by
  let f := fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k
  have hfin : IntegrableOn f (Set.Ioc (0:ℝ) 3) volume :=
    (bMoment_integrableOn_finite k m).mono_set Set.Ioc_subset_Icc_self
  obtain ⟨hinf, ht⟩ := planarUpper_moment_exact_tail k m hm
  have hTail : (∫ s in Set.Ioi (3:ℝ), f s) = (bMomentTailQ k m : ℝ) := by
    rw [ht]
    unfold bMomentTailQ
    push_cast
    rfl
  have hSplit : planarUpperMoment k m =
      (∫ s in (0:ℝ)..3, f s) + (bMomentTailQ k m : ℝ) := by
    change (∫ s in Set.Ioi (0:ℝ), f s) = _
    rw [← bMoment_split,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hfin hinf,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤3), hTail]
  let low := fun i : Fin 4 ↦ (bPanelQuad i k m : ℝ)
  let J := fun i : Fin 4 ↦ ∫ s in (bPanelLeft i : ℝ)..(bPanelRight i : ℝ), f s
  let err := fun i : Fin 4 ↦ ((2/3 : ℝ)^k * planarUpperBinomialRemainder k) *
    (((bPanelRight i : ℝ)^(m+1)-(bPanelLeft i : ℝ)^(m+1))/((m+1 : ℕ) : ℝ))
  have he : (∑ i : Fin 4, err i) = (bMomentErrorQ k m : ℝ) := by
    rw [bMomentErrorQ_cast]
    norm_num [Fin.sum_univ_four, err, bPanelLeft, bPanelRight]
    ring
  have hJ : (∑ i : Fin 4, J i) = ∫ s in (0:ℝ)..3, f s := bMoment_integral_panel_sum k m
  have hQ : (bMomentLowerQ k m : ℝ) =
      (bMomentTailQ k m : ℝ) + ∑ i : Fin 4, low i := by
    unfold bMomentLowerQ
    push_cast
    rfl
  have hl : (∑ i : Fin 4, low i) ≤ ∑ i : Fin 4, J i :=
    Finset.sum_le_sum (fun i _ ↦ (bPanelQuad_bounds i k m hk hK).1)
  have hh : (∑ i : Fin 4, J i) ≤ ∑ i : Fin 4, (low i+err i) :=
    Finset.sum_le_sum (fun i _ ↦ (bPanelQuad_bounds i k m hk hK).2)
  rw [Finset.sum_add_distrib, he, hJ] at hh
  rw [hJ] at hl
  rw [hSplit, Rat.cast_add, hQ]
  constructor <;> linarith

end TuranConvex
