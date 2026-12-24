module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.LiteralFourierManuscriptPolarChart
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace TuranConvex

/-- Pull back a genuine compact unit-ball integrand by the physical polar chart.
Only the actual positive-radius pullback needs to be continuous; its value at
the single omitted origin is irrelevant. Integrability follows from compact
physical cutoff and is not a premise. -/
public theorem manuscript_actual_unit_ball_positive_radial_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℂ)
    (g : sphere (0:E) 1 × ℝ → ℂ) (hg : Continuous g)
    (hRay : ∀ (ω : sphere (0:E) 1) (r : ℝ), 0 < r → f (r • (ω:E)) = g (ω,r)) :
    let S := sphere (0:E) 1
    let m := Module.finrank ℝ E - 1
    let B := closedBall (0:E) 1
    IntegrableOn f B μ ∧
      (∫ x in B, f x ∂μ) =
        ∫ ω : S, (∫ r in Ioc (0:ℝ) 1, r^m • g (ω,r)) ∂μ.toSphere := by
  intro S m B
  let ν := μ.toSphere
  let R := Ioi (0:ℝ)
  let ρ := Measure.volumeIoiPow m
  let a : R := ⟨1, zero_lt_one⟩
  let a₂ : R := ⟨2, zero_lt_two⟩
  let W := (univ : Set S) ×ˢ Iic a
  let L := fun z : S × R => g (z.1,z.2.val)
  let G := W.indicator L
  let F := B.indicator f
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  have hLc : Continuous L := hg.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hK : IsCompact ((univ : Set S) ×ˢ Icc (0:ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hWm : MeasurableSet W := MeasurableSet.univ.prod measurableSet_Iic
  have hWsub : W ⊆ (univ : Set S) ×ˢ Iio a₂ := by
    intro z hz
    have ha : a < a₂ := by
      change (1:ℝ) < 2
      exact one_lt_two
    exact ⟨mem_univ _, lt_of_le_of_lt hz.2 ha⟩
  have hρm : ρ (Iio a₂) < ∞ := by
    show Measure.volumeIoiPow m (Iio a₂) < ∞
    rw [Measure.volumeIoiPow_apply_Iio]
    exact ENNReal.ofReal_lt_top
  have hWf : (ν.prod ρ) W < ∞ := by
    calc
      _ ≤ (ν.prod ρ) ((univ : Set S) ×ˢ Iio a₂) := measure_mono hWsub
      _ = ν univ * ρ (Iio a₂) := Measure.prod_prod (μ := ν) (ν := ρ) (univ : Set S) (Iio a₂)
      _ < ∞ := ENNReal.mul_lt_top (measure_lt_top ν _) hρm
  have hLi : IntegrableOn L W (ν.prod ρ) := by
    apply (integrableOn_const (C := C) hWf.ne).mono' hLc.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hWm] with z hz
    exact hC (z.1,z.2.val) ⟨mem_univ _, z.2.property.out.le, hz.2⟩
  have hGi : Integrable G (ν.prod ρ) := (integrable_indicator_iff hWm).mpr hLi
  have hW (ω : S) (r : R) : (ω,r) ∈ W ↔ (r.val • (ω:E)) ∈ B := by
    have hN : ‖(ω:E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    simp only [W,mem_prod,mem_univ,true_and]
    change r.val ≤ 1 ↔ (r.val • (ω:E)) ∈ closedBall (0:E) 1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos r.property.out, hN, mul_one]
  have hG (ω : S) (r : R) : G (ω,r) = F (r.val • (ω:E)) := by
    change W.indicator L (ω,r) = B.indicator f (r.val • (ω:E))
    by_cases hr : (ω,r) ∈ W
    · rw [indicator_of_mem hr,indicator_of_mem ((hW ω r).mp hr)]
      exact (hRay ω r.val r.property.out).symm
    · rw [indicator_of_notMem hr,indicator_of_notMem (fun h => hr ((hW ω r).mpr h))]
  let N := ({0}ᶜ : Set E)
  let e := (homeomorphUnitSphereProd E).toMeasurableEquiv
  have hN : MeasurableSet N := (measurableSet_singleton (0:E)).compl
  have hMP : MeasurePreserving e (μ.comap ((↑) : N → E)) (ν.prod ρ) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hG' : Integrable (fun z : S × R => F ((homeomorphUnitSphereProd E).symm z).val)
      (ν.prod ρ) := by
    apply hGi.congr
    refine Filter.Eventually.of_forall fun z => ?_
    change G z = F ((homeomorphUnitSphereProd E).symm z).val
    rw [homeomorphUnitSphereProd_symm_apply_coe]
    exact hG z.1 z.2
  have hFN : IntegrableOn F N μ := by
    apply (integrableOn_iff_comap_subtypeVal hN).mpr
    have hh := hMP.integrable_comp_of_integrable hG'
    refine hh.congr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    exact congrArg (fun t : N => F t.val) (e.symm_apply_apply x)
  have hFi : Integrable F μ := by
    change Integrable F (μ.restrict N) at hFN
    rwa [restrict_compl_singleton] at hFN
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  refine ⟨(integrable_indicator_iff hBm).mp hFi,?_⟩
  have hPolar := (manuscript_physical_polar_integral μ F hFi).2
  have hJ (ω : S) :
      (∫ r : R, F (r.val • (ω:E)) ∂ρ) = ∫ r in Ioc (0:ℝ) 1, r^m • g (ω,r) := by
    have hw : Measurable (fun r : R => Real.toNNReal (r.val ^ m)) :=
      (measurable_subtypeVal.pow_const m).real_toNNReal
    calc
      _ = ∫ r in Ioi (0:ℝ), r^m • F (r • (ω:E)) := by
        simp only [ρ,Measure.volumeIoiPow,ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul hw,
          integral_subtype_comap measurableSet_Ioi
            (fun r => Real.toNNReal (r^m) • F (r • (ω:E)))]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        change Real.toNNReal (r^m) • F (r • (ω:E)) = r^m • F (r • (ω:E))
        rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
      _ = ∫ r in Ioi (0:ℝ), (Iic 1).indicator (fun r => r^m • g (ω,r)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        let r' : R := ⟨r,hr⟩
        have hf := (hG ω r').symm
        change F (r • (ω:E)) = W.indicator L (ω,r') at hf
        change r^m • F (r • (ω:E)) = _
        rw [hf]
        by_cases h : r ≤ 1
        · rw [indicator_of_mem (show (ω,r') ∈ W from ⟨mem_univ _,h⟩),indicator_of_mem h]
        · rw [indicator_of_notMem (fun q : (ω,r') ∈ W => h q.2),indicator_of_notMem h,smul_zero]
      _ = _ := by rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic]
  calc
    _ = ∫ x : E, F x ∂μ := (integral_indicator hBm).symm
    _ = ∫ ω : S, (∫ r : R, F (r.val • (ω:E)) ∂ρ) ∂ν := hPolar
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hJ)

end TuranConvex
