module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualSphericalHaarLatitude
import TuranConvex.ManuscriptActualPositiveLatitudeRadiusMeasure
import TuranConvex.ManuscriptSphericalAxisTangentHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace TuranConvex

/-- Physical one-dimensional radius on the original spherical cap.
The transverse Haar direction is left as an exact parameter and the
true density r^(D−2)/sqrt(1−r²) is explicit. Apply with axis −θ to
the negative cap. No tangent Lebesgue graph or vector IBP is needed. -/
public theorem manuscript_actual_positive_cap_latitude_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2 ≤ Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖ = 1)
    (f : E → ℂ) (hf : Continuous f)
    (hCut : ∀ x : E, inner ℝ θ x ≤ 0 → f x = 0) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let m := Module.finrank ℝ W-1
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    let σ := (volume : Measure W).toSphere
    (∫ ω : sphere (0:E) 1, f ω.val ∂(volume : Measure E).toSphere) =
      ∫ r in Ioo (0:ℝ) 1, (r^m/k r) •
        ∫ ω : sphere (0:W) 1, f (k r • θ+r • (ω.val:E)) ∂σ := by
  intro W m k σ
  let S := sphere (0:W) 1
  let J := Ioo (0:ℝ) 1
  let Y := Ioo (-1:ℝ) 1
  let wb := fun y : ℝ => ENNReal.ofReal (k y ^ m/k y)
  let wr := fun r : ℝ => Real.toNNReal (r^m/k r)
  let β := (volume.restrict Y).withDensity wb
  let γ := (volume.restrict J).withDensity (fun r => (wr r : ℝ≥0∞))
  have hRank : Module.finrank ℝ W+1 = Module.finrank ℝ E :=
    (manuscript_spherical_axis_tangent_haar θ hθ).1
  have hWpos : 0 < Module.finrank ℝ W := by omega
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) hWpos
  let U := fun (y : ℝ) (ω : S) => y • θ+k y • (ω.val:E)
  let V := fun (r : ℝ) (ω : S) => k r • θ+r • (ω.val:E)
  let F := fun y : ℝ => ∫ ω : S, f (U y ω) ∂σ
  let H := fun r : ℝ => ∫ ω : S, f (V r ω) ∂σ
  have hSelf : inner ℝ θ θ = 1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hU (y : ℝ) (ω : S) : inner ℝ θ (U y ω) = y := by
    have hv : inner ℝ θ (ω.val:E) = 0 := ω.val.property
    change inner ℝ θ (y • θ+k y • (ω.val:E)) = y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hSelf,hv,mul_one,mul_zero,add_zero]
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hLat : (∫ ω : sphere (0:E) 1, f ω.val ∂(volume : Measure E).toSphere) = ∫ y, F y ∂β :=
    manuscript_actual_spherical_haar_latitude hDim θ hθ f hf
  have hβ (y : ℝ) (hy : y ≤ 0) : F y = 0 := by
    unfold F
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun ω => hCut _ ?_
    rwa [hU]
  have hβY : ∀ᵐ y ∂β, y ∈ Y :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hRestr : β.restrict J = (volume.restrict J).withDensity wb := by
    change (((volume : Measure ℝ).restrict Y).withDensity wb).restrict J = _
    rw [restrict_withDensity hJ,Measure.restrict_restrict hJ]
    have hSub : J ⊆ Y := fun _ hy => ⟨neg_one_lt_zero.trans hy.1,hy.2⟩
    rw [inter_eq_left.mpr hSub]
  have hFpos : (∫ y, F y ∂β) = ∫ y, F y ∂(volume.restrict J).withDensity wb := by
    rw [← hRestr,← integral_indicator hJ]
    apply integral_congr_ae
    filter_upwards [hβY] with y hy
    by_cases h : y ∈ J
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hβ y (le_of_not_gt (fun hp => h ⟨hp,hy.2⟩))]
  have hRadius : MeasurePreserving k ((volume.restrict J).withDensity wb) γ :=
    manuscript_actual_positive_latitude_radius_measure m
  have hRad0 (y : ℝ) (hy : y ∈ J) : 0 ≤ 1-y^2 := by
    have hh : (y:ℝ)^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hy.1.le hy.2.le 2
    simpa only [one_pow] using sub_nonneg.mpr hh
  have hkk (y : ℝ) (hy : y ∈ J) : k (k y) = y := by
    change Real.sqrt (1-(k y)^2) = _
    rw [show (k y)^2 = 1-y^2 from Real.sq_sqrt (hRad0 y hy),sub_sub_cancel,Real.sqrt_sq_eq_abs,abs_of_pos hy.1]
  have hHc : Continuous (fun z : ℝ × S => f (V z.1 z.2)) := by
    have hInc : Continuous (fun ω : S => (ω.val:E)) :=
      (continuous_subtypeVal : Continuous (fun x : W => (x:E))).comp continuous_subtypeVal
    exact hf.comp (((hk.comp continuous_fst).smul continuous_const).add
      (continuous_fst.smul (hInc.comp continuous_snd)))
  have hHm : StronglyMeasurable H := hHc.stronglyMeasurable.integral_prod_right'
  calc
    _ = ∫ y, F y ∂β := hLat
    _ = ∫ y, F y ∂(volume.restrict J).withDensity wb := hFpos
    _ = ∫ y, H (k y) ∂(volume.restrict J).withDensity wb := by
      apply integral_congr_ae
      filter_upwards [(withDensity_absolutelyContinuous (volume.restrict J) wb).ae_le
        (ae_restrict_mem hJ)] with y hy
      have he (ω : S) : f (U y ω) = f (V (k y) ω) := by simp only [U,V,hkk y hy]
      exact integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∫ r, H r ∂γ := by
      have hMeas : AEStronglyMeasurable H (Measure.map k ((volume.restrict J).withDensity wb)) :=
        hHm.aestronglyMeasurable
      rw [← integral_map hRadius.measurable.aemeasurable hMeas,hRadius.map_eq]
    _ = _ := by
      have hw : Measurable wr := ((measurable_id.pow_const m).div hk.measurable).real_toNNReal
      change (∫ r, H r ∂(volume.restrict J).withDensity (fun r => (wr r : ℝ≥0∞))) = _
      rw [integral_withDensity_eq_integral_smul hw]
      apply setIntegral_congr_fun hJ
      intro r hr
      change wr r • H r = (r^m/k r) • H r
      rw [NNReal.smul_def,Real.coe_toNNReal _ (div_nonneg (pow_nonneg hr.1.le _) (Real.sqrt_nonneg _))]

end TuranConvex
