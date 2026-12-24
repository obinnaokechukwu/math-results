module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
import TuranConvex.ManuscriptActualSphericalHaarLatitude
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace TuranConvex

/-- Actual central spherical Haar latitude reweighting and transverse-first Fubini for the genuine integrable row. -/
public theorem manuscript_actual_central_masked_latitude_reweight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2≤Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖=1)
    (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let n := Module.finrank ℝ W-1
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    let σ := (volume : Measure W).toSphere
    let ri := (volume : Measure ℝ).restrict (Ioo (-1:ℝ) 1)
    let F := fun v : S × ℝ =>
      ((k v.2)^n/k v.2) • (manuscriptLatitudeCentralMask v.2 •
        f (v.2 • θ+k v.2 • (v.1.val:E)))
    Integrable F (σ.prod ri) →
      (∫ w : sphere (0:E) 1, manuscriptLatitudeCentralMask (inner ℝ θ w.val) •
        f w.val ∂(volume : Measure E).toSphere)=
      ∫ η : S, ∫ y, F (η,y) ∂ri ∂σ := by
  intro W S n k σ ri F hI
  let J := Ioo (-1:ℝ) 1
  let _ : IsFiniteMeasure ri := ⟨by
    rw [show ri univ=(volume : Measure ℝ) J from Measure.restrict_apply_univ J]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hData := manuscript_latitude_physical_masks_data
  let b := fun x : E => manuscriptLatitudeCentralMask (inner ℝ θ x) • f x
  have hMask : Continuous manuscriptLatitudeCentralMask := (hData.2.2.2.1 0).2.continuous
  have hb : Continuous b := (hMask.comp (continuous_const.inner continuous_id)).smul hf
  have hLat := manuscript_actual_spherical_haar_latitude hDim θ hθ b hb
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hSelf : inner ℝ θ θ=1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hs (a : ℝ) (v : S) : inner ℝ θ (a • θ+k a • (v.val:E))=a := by
    have hv : inner ℝ θ (v.val:E)=0 := v.val.property
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hSelf,mul_one,hv,mul_zero,add_zero]
  let ρ := fun y : ℝ => Real.toNNReal ((k y)^n/k y)
  have hρ : Measurable ρ := ((hk.measurable.pow_const n).div hk.measurable).real_toNNReal
  let G := fun y : ℝ => ∫ u : S, b (y • θ+k y • (u.val:E)) ∂σ
  have hh : (∫ w : sphere (0:E) 1, b w.val ∂(volume : Measure E).toSphere) =
      ∫ y, ∫ u : S, F (u,y) ∂σ ∂ri := by
    rw [show (∫ w : sphere (0:E) 1, b w.val ∂(volume : Measure E).toSphere)=
      (∫ y, G y ∂ri.withDensity (fun y => (ρ y : ℝ≥0∞))) from hLat]
    rw [integral_withDensity_eq_integral_smul hρ]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change ρ y • G y=_
    rw [NNReal.smul_def,Real.coe_toNNReal _
      (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))]
    rw [show G y=∫ u : S, b (y • θ+k y • (u.val:E)) ∂σ from rfl,← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun u => by
      simp only [b,F,hs]
      rfl)
  calc
    _ = ∫ y, ∫ u : S, F (u,y) ∂σ ∂ri := hh
    _ = _ := (integral_integral_swap hI).symm

end TuranConvex
