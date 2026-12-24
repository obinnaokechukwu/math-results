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


@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

theorem bMomentSupport_measurable : Measurable planarStarSlopeSupport := by
  unfold planarStarSlopeSupport
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

theorem bMomentSupport_bounds {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 3) :
    1 ≤ planarStarSlopeSupport s ∧ planarStarSlopeSupport s ≤ 3/2 := by
  unfold planarStarSlopeSupport
  split_ifs with h1 h2 h3 h4
  · norm_num
  · have hi : 0 ≤ (s-1)^2 := sq_nonneg _
    have hsq : (s-1)^2 ≤ (1/2 : ℝ)^2 := by
      exact (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    constructor <;> linarith
  · constructor <;> linarith
  · have hi : 0 ≤ (s-2)^2 := sq_nonneg _
    have hsq : (s-2)^2 ≤ (1:ℝ)^2 := by
      exact (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    constructor <;> linarith
  · exact (h4 hs.2).elim

theorem bMoment_integrableOn_finite (k m : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Icc (0:ℝ) 3) volume := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 3)
  let _ : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hm : Measurable (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) :=
    (measurable_id.pow_const _).div (bMomentSupport_measurable.pow_const _)
  refine (integrable_const ((3:ℝ)^m)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
  obtain ⟨hsH,_⟩ := bMomentSupport_bounds hs
  have hp : (0:ℝ) < (planarStarSlopeSupport s)^k := pow_pos (zero_lt_one.trans_le hsH) _
  have hpk : 1 ≤ (planarStarSlopeSupport s)^k := one_le_pow₀ hsH
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hs.1 _) hp.le)]
  calc
    _ ≤ s^m := (div_le_self (pow_nonneg hs.1 _) hpk)
    _ ≤ _ := pow_le_pow_left₀ hs.1 hs.2 _

theorem bMoment_split : Set.Ioc (0:ℝ) 3 ∪ Set.Ioi (3:ℝ) = Set.Ioi 0 := by
  ext s
  constructor
  · rintro (⟨h,_⟩ | h)
    · exact h
    · exact (by norm_num : (0:ℝ) < 3).trans h
  · intro h
    by_cases ht : s ≤ 3
    · exact Or.inl ⟨h,ht⟩
    · exact Or.inr (lt_of_not_ge ht)

/-- Actual slope moments are integrable on the positive half-line whenever the tail exponent is <-1. -/
theorem planarUpper_moment_integrable_material (k m : ℕ) (hkm : m+1 < k) :
    IntegrableOn (fun s : ℝ ↦ s^m/(planarStarSlopeSupport s)^k) (Set.Ioi (0 : ℝ)) volume := by
  rw [← bMoment_split, integrableOn_union]
  exact ⟨(bMoment_integrableOn_finite k m).mono_set Set.Ioc_subset_Icc_self,
    (planarUpper_moment_exact_tail k m hkm).1⟩

end TuranConvex
