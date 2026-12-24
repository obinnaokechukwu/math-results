module

public import TuranConvex.ManuscriptScaledCapRadialWeightRow
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
import TuranConvex.ManuscriptActualPositiveCapLatitudeIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Metric MeasureTheory
namespace TuranConvex

/-- The literal measured positive cap after moving the transverse
Haar average outside the radial integral. Both orders are justified
by the actual bounded compact row: the 3/4 height cutoff prevents
approaching the apparent 1/sqrt(1-r²) singularity. -/
public theorem manuscript_actual_positive_masked_cap_integral_transverse_first
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (hDim : 2≤Module.finrank ℝ E) (θ : E) (hθ : ‖θ‖=1)
    (f : E → ℂ) (hf : Continuous f) :
    let W := LinearMap.ker ((innerSL ℝ θ).toLinearMap)
    let S := sphere (0:W) 1
    let n := Module.finrank ℝ W-1
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    let σ := (volume : Measure W).toSphere
    let ri := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
    let F := fun v : S × ℝ =>
      (v.2^n/k v.2) • (manuscriptLatitudeCapMask (k v.2) •
        f (k v.2 • θ+v.2 • (v.1.val:E)))
    Integrable F (σ.prod ri) ∧ (∀ η : S, Integrable (fun r => F (η,r)) ri) ∧
      (∫ w : sphere (0:E) 1, manuscriptLatitudeCapMask (inner ℝ θ w.val) •
        f w.val ∂(volume : Measure E).toSphere)=
      ∫ η : S, ∫ r, F (η,r) ∂ri ∂σ := by
  intro W S n k σ ri F
  let J := Ioo (0:ℝ) 1
  let _ : IsFiniteMeasure ri := ⟨by
    rw [show ri univ=(volume : Measure ℝ) J from Measure.restrict_apply_univ J]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hData := manuscript_latitude_physical_masks_data
  let b := fun x : E => manuscriptLatitudeCapMask (inner ℝ θ x) • f x
  have hMask : Continuous manuscriptLatitudeCapMask := (hData.2.2.2.1 0).1.continuous
  have hb : Continuous b := (hMask.comp (continuous_const.inner continuous_id)).smul hf
  have hzero (x : E) (hx : inner ℝ θ x≤0) : b x=0 := by
    change manuscriptLatitudeCapMask (inner ℝ θ x) • f x=0
    rw [hData.1 _ (hx.trans (by norm_num)),zero_smul]
  have hLat := manuscript_actual_positive_cap_latitude_integral hDim θ hθ b hb hzero
  let kA := fun r : ℝ => max (1/2:ℝ) (k r)
  let F₀ := fun v : S × ℝ => (v.2^n/kA v.2) •
    (manuscriptLatitudeCapMask (k v.2) • f (k v.2 • θ+v.2 • (v.1.val:E)))
  have hk : Continuous k := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hkA : Continuous kA := continuous_const.max hk
  have hv₀ : Continuous (fun η : S => (η.val:E)) :=
    (continuous_subtypeVal : Continuous (fun y : W => (y:E))).comp continuous_subtypeVal
  have hA : Continuous F₀ :=
    ((continuous_snd.pow n).div (hkA.comp continuous_snd)
      (fun r => ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)))).smul
    (((hMask.comp hk).comp continuous_snd).smul
      (hf.comp (((hk.comp continuous_snd).smul continuous_const).add
        (continuous_snd.smul (hv₀.comp continuous_fst)))))
  have hSet : IsCompact (univ ×ˢ Icc (0:ℝ) 1 : Set (S × ℝ)) :=
    (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0:W) 1)).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hSet.exists_bound_of_continuousOn hA.continuousOn
  have hAE : ∀ᵐ (v : S × ℝ) ∂σ.prod ri, v.2∈J :=
    (Measure.ae_prod_iff_ae_ae (μ := σ) (ν := ri)
      (measurableSet_Ioo.preimage measurable_snd)).2
      (ae_of_all _ (fun _ => ae_restrict_mem measurableSet_Ioo))
  have hI₀ : Integrable F₀ (σ.prod ri) := (integrable_const B).mono'
    hA.aestronglyMeasurable (hAE.mono (fun v hv => hB v ⟨mem_univ _,Ioo_subset_Icc_self hv⟩))
  have hExact (v : S × ℝ) (hv : v.2∈J) : F₀ v=F v := by
    by_cases H : (1/2:ℝ)≤k v.2
    · simp only [F₀,F,kA,max_eq_right H]
    · have hSmall : k v.2≤3/4 := (le_of_not_ge H).trans (by norm_num)
      simp only [F₀,F,hData.1 _ hSmall,zero_smul,smul_zero]
  have hI : Integrable F (σ.prod ri) := hI₀.congr (hAE.mono (fun v hv => hExact v hv))
  have hAll (η : S) : Integrable (fun r => F (η,r)) ri := by
    have hC := hA.comp (continuous_const.prodMk continuous_id : Continuous (fun r : ℝ => (η,r)))
    have hOn : IntegrableOn (fun r : ℝ => F₀ (η,r)) (Icc 0 1) :=
      hC.continuousOn.integrableOn_compact isCompact_Icc
    have hOn' : Integrable (fun r : ℝ => F₀ (η,r)) ri := hOn.mono_set Ioo_subset_Icc_self
    exact hOn'.congr ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun r hr => hExact (η,r) hr))
  refine ⟨hI,hAll,?_⟩
  have hSelf : inner ℝ θ θ=1 := by rw [real_inner_self_eq_norm_sq,hθ,one_pow]
  have hs (a : ℝ) (v : S) : inner ℝ θ (k a • θ+a • (v.val:E))=k a := by
    have hv : inner ℝ θ (v.val:E)=0 := v.val.property
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hSelf,mul_one,hv,mul_zero,add_zero]
  have hh : (∫ w : sphere (0:E) 1, b w.val ∂(volume : Measure E).toSphere) =
      ∫ r, ∫ u : S, F (u,r) ∂σ ∂ri := by
    rw [hLat]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    change (r^n/k r) • (∫ ω : S, b (k r • θ+r • (ω.val:E)) ∂σ) =
      ∫ u : S, F (u,r) ∂σ
    rw [← integral_smul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    simp only [b,F,hs]
  calc
    _ = ∫ r, ∫ u : S, F (u,r) ∂σ ∂ri := hh
    _ = _ := (integral_integral_swap hI).symm

end TuranConvex
