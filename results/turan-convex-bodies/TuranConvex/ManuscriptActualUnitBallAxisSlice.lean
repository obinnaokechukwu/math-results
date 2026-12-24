module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Linarith

open Set Metric MeasureTheory
open scoped Pointwise

namespace TuranConvex

/-- True physical unit-ball slice in the actual axial orthogonal chart.
After Fubini the transverse Haar slice is scaled back to its true unit
ball, so the radial cross-section mass has its exact dimension power.
No Fourier, conditional-measure, or compensating endpoint hypothesis. -/
public theorem manuscript_actual_unit_ball_axis_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (θ : E) (hθ : ‖θ‖ = 1) (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let k := fun y : ℝ => Real.sqrt (1-y^2)
    let n := Module.finrank ℝ W
    (∫ x in closedBall (0:E) 1, f x) =
      ∫ y in Ioo (-1:ℝ) 1, k y ^ n •
        (∫ v in closedBall (0:W) 1, f (y • θ + k y • (v:E))) := by
  intro W k n
  let μ : Measure E := volume
  let ν : Measure W := volume
  let ρ : Measure ℝ := volume
  let B := closedBall (0:E) 1
  let L := fun z : ℝ × W => z.1 • θ+(z.2:E)
  let F := B.indicator f
  obtain ⟨_,e,he,_,hE⟩ := manuscript_spherical_axis_tangent_haar θ hθ
  have hL : MeasurePreserving L (ρ.prod ν) μ := by
    have hEq : L = fun z : ℝ × W => e (WithLp.toLp 2 z) := by
      funext z
      exact (he z.1 z.2).symm
    rw [hEq]
    exact hE
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hFi : Integrable F μ :=
    (integrable_indicator_iff hB).mpr (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hI : Integrable (fun z : ℝ × W => F (L z)) (ρ.prod ν) :=
    hL.integrable_comp_of_integrable hFi
  have hFm : AEStronglyMeasurable F (Measure.map L (ρ.prod ν)) := by
    rw [hL.map_eq]
    exact hFi.aestronglyMeasurable
  have hPull : (∫ x, F x ∂μ) = ∫ z : ℝ × W, F (L z) ∂(ρ.prod ν) := by
    rw [← integral_map hL.measurable.aemeasurable hFm,hL.map_eq]
  have hNorm (y : ℝ) (v : W) : ‖L (y,v)‖ ^ 2 = y^2+‖v‖^2 := by
    have hO : inner ℝ (y • θ) (v:E) = 0 := by
      have hv : inner ℝ θ (v:E) = 0 := v.property
      rw [real_inner_smul_left,hv,mul_zero]
    calc
      _ = ‖y • θ‖^2+‖(v:E)‖^2 := by
        simpa only [L,pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hO
      _ = _ := by
        have hvNorm : ‖(v:E)‖ = ‖v‖ := rfl
        rw [norm_smul,Real.norm_eq_abs,hθ,mul_one,sq_abs,hvNorm]
  let Y := Icc (-1:ℝ) 1
  have hCut (y : ℝ) (v : W) : L (y,v) ∈ B ↔ y ∈ Y ∧ v ∈ closedBall (0:W) (k y) := by
    rw [show L (y,v) ∈ B ↔ ‖L (y,v)‖ ≤ 1 from mem_closedBall_zero_iff,
      ← sq_le_sq₀ (norm_nonneg (L (y,v))) zero_le_one, hNorm,one_pow]
    constructor
    · intro hh
      have hy₂ : y^2 ≤ 1 := (le_add_of_nonneg_right (sq_nonneg ‖v‖)).trans hh
      have hyAbs : |y| ≤ 1 := by
        apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
        simpa only [sq_abs,one_pow] using hy₂
      have hk₂ : (k y)^2 = 1-y^2 := Real.sq_sqrt (sub_nonneg.mpr hy₂)
      refine ⟨abs_le.mp hyAbs,mem_closedBall_zero_iff.mpr ?_⟩
      apply (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mp
      rw [hk₂]
      linarith only [hh]
    · rintro ⟨hy,hv⟩
      have hyAbs : |y| ≤ 1 := abs_le.mpr hy
      have hy₂ : y^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg y) zero_le_one).mpr hyAbs
      have hk₂ : (k y)^2 = 1-y^2 := Real.sq_sqrt (sub_nonneg.mpr hy₂)
      have hh := (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg (1-y^2))).mpr
        (mem_closedBall_zero_iff.mp hv)
      change ‖v‖^2 ≤ (k y)^2 at hh
      rw [hk₂] at hh
      linarith only [hh]
  let J := fun y : ℝ => ∫ v in closedBall (0:W) (k y), f (L (y,v)) ∂ν
  have hJ (y : ℝ) : (∫ v : W, F (L (y,v)) ∂ν) = Y.indicator J y := by
    by_cases hy : y ∈ Y
    · rw [indicator_of_mem hy]
      calc
        _ = ∫ v : W, (closedBall (0:W) (k y)).indicator (fun v => f (L (y,v))) v ∂ν := by
          apply integral_congr_ae
          refine Filter.Eventually.of_forall fun v => ?_
          change B.indicator f (L (y,v)) = _
          by_cases hv : v ∈ closedBall (0:W) (k y)
          · rw [indicator_of_mem ((hCut y v).mpr ⟨hy,hv⟩),indicator_of_mem hv]
          · rw [indicator_of_notMem (fun h => hv ((hCut y v).mp h).2),indicator_of_notMem hv]
        _ = _ := integral_indicator isClosed_closedBall.measurableSet
    · rw [indicator_of_notMem hy]
      apply integral_eq_zero_of_ae
      refine Filter.Eventually.of_forall fun v => ?_
      exact indicator_of_notMem (fun h => hy ((hCut y v).mp h).1) f
  have hScale (y : ℝ) (hy : y ∈ Ioo (-1:ℝ) 1) :
      J y = k y ^ n • ∫ v in closedBall (0:W) 1, f (y • θ+k y • (v:E)) ∂ν := by
    have hz : 0 < 1-y^2 := by
      have hh : 0 < (1-y)*(1+y) := mul_pos (sub_pos.mpr hy.2) (by linarith only [hy.1])
      nlinarith only [hh]
    have hk : 0 < k y := Real.sqrt_pos.mpr hz
    let eK : W ≃ᵐ W := (Homeomorph.smul (α := W) (Units.mk0 (k y) hk.ne')).toMeasurableEquiv
    let T := fun v : W => f (L (y,v))
    have hSet : eK ⁻¹' closedBall (0:W) (k y) = closedBall (0:W) 1 := by
      ext v
      change k y • v ∈ closedBall (0:W) (k y) ↔ v ∈ closedBall (0:W) 1
      rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      simpa only [mul_one] using (mul_le_mul_iff_of_pos_left hk : k y * ‖v‖ ≤ k y * 1 ↔ ‖v‖ ≤ 1)
    have hPow : 0 < k y ^ n := pow_pos hk n
    have hMap : Measure.map eK ν = ENNReal.ofReal ((k y ^ n)⁻¹) • ν := by
      change Measure.map (fun v : W => k y • v) ν = _
      rw [ν.map_addHaar_smul hk.ne',abs_of_nonneg (inv_nonneg.mpr hPow.le)]
    have hh : (∫ v in closedBall (0:W) 1, f (y • θ+k y • (v:E)) ∂ν) =
        (k y ^ n)⁻¹ • J y := by
      calc
        _ = ∫ v in closedBall (0:W) 1, T (eK v) ∂ν := by
          apply setIntegral_congr_fun isClosed_closedBall.measurableSet
          intro v _
          change f (y • θ+k y • (v:E)) = f (y • θ+((k y • v:W):E))
          rw [Submodule.coe_smul]
        _ = ∫ v in closedBall (0:W) (k y), T v ∂Measure.map eK ν := by
          rw [setIntegral_map_equiv,hSet]
        _ = _ := by
          rw [hMap,Measure.restrict_smul,integral_smul_measure,
            ENNReal.toReal_ofReal (inv_nonneg.mpr hPow.le)]
    rw [hh,smul_smul,mul_inv_cancel₀ (pow_pos hk n).ne',one_smul]
  change (∫ x in B, f x ∂μ) = _
  calc
    _ = ∫ x, F x ∂μ := (integral_indicator hB).symm
    _ = ∫ z : ℝ × W, F (L z) ∂(ρ.prod ν) := hPull
    _ = ∫ y : ℝ, (∫ v : W, F (L (y,v)) ∂ν) ∂ρ := integral_prod _ hI
    _ = ∫ y : ℝ, Y.indicator J y ∂ρ := integral_congr_ae (Filter.Eventually.of_forall hJ)
    _ = ∫ y in Y, J y ∂ρ := integral_indicator measurableSet_Icc
    _ = ∫ y in Ioo (-1:ℝ) 1, J y ∂ρ := integral_Icc_eq_integral_Ioo' (measure_singleton _) (measure_singleton _)
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hScale

end TuranConvex
