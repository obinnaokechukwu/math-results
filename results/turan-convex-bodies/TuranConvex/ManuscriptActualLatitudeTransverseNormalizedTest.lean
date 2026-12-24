module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Prod

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Actual normalized-vector test on the finite physical transverse
sector with its true Haar power density. Both integrability and the
weighted Bochner integral are supplied for the measured latitude chart. -/
public theorem transverseNormalizedTest
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (L : ℝ × ℝ → E) (hL : Continuous L) (f : E → ℂ) (hf : Continuous f) :
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let η := (volume.restrict V).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^m))
    let F := fun z => f (‖L z‖⁻¹ • L z)
    IsFiniteMeasure η → Integrable F η ∧ (∫ z, F z ∂η) = ∫ z in V, z.2^m • F z := by
  intro V η F hη
  let N := fun x : E => ‖x‖⁻¹ • x
  let w := fun z : ℝ × ℝ => Real.toNNReal (z.2^m)
  have hw : Measurable w := (measurable_snd.pow_const m).real_toNNReal
  have hN : Measurable N := (continuous_norm.measurable.inv).smul measurable_id
  have hF : Measurable F := hf.measurable.comp (hN.comp hL.measurable)
  have hUnit (x : E) : N x ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall_zero_iff]
    by_cases hx : x = 0
    · simp only [N,hx,smul_zero,norm_zero,zero_le_one]
    · change ‖‖x‖⁻¹ • x‖ ≤ 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  let _ : IsFiniteMeasure η := hη
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
  have hB : ∀ᵐ z ∂η, ‖F z‖ ≤ C :=
    Filter.Eventually.of_forall fun z => hC (N (L z)) (hUnit (L z))
  refine ⟨(integrable_const C).mono' hF.aestronglyMeasurable hB,?_⟩
  have hV : MeasurableSet V :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).measurableSet
  calc
    _ = ∫ z in V, w z • F z := integral_withDensity_eq_integral_smul hw F
    _ = _ := by
      apply setIntegral_congr_fun hV
      intro z hz
      change Real.toNNReal (z.2^m) • F z = z.2^m • F z
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hz.1.le _)]

end TuranConvex
