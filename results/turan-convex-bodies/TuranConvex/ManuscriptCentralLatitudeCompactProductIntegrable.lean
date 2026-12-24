module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
namespace TuranConvex

/-- Original compact product and every fibre integrability argument for the
central latitude, with the genuine masked row already continuous. -/
public theorem manuscript_central_latitude_compact_product_integrable
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (hS : IsCompact (Set.univ : Set S))
    (σ : Measure S) [IsFiniteMeasure σ]
    (F : S × ℝ → ℂ) (hF : Continuous F) :
    let ri := (volume : Measure ℝ).restrict (Ioo (-1:ℝ) 1)
    Integrable F (σ.prod ri) ∧ (∀ η : S, Integrable (fun y => F (η,y)) ri) := by
  intro ri
  let J := Ioo (-1:ℝ) 1
  let _ : IsFiniteMeasure ri := ⟨by
    rw [show ri univ=(volume : Measure ℝ) J from Measure.restrict_apply_univ J]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hSet : IsCompact (univ ×ˢ Icc (-1:ℝ) 1 : Set (S × ℝ)) :=
    hS.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hSet.exists_bound_of_continuousOn hF.continuousOn
  have hAE : ∀ᵐ v : S × ℝ ∂σ.prod ri, v.2∈J :=
    (Measure.ae_prod_iff_ae_ae (μ := σ) (ν := ri)
      (measurableSet_Ioo.preimage measurable_snd)).2
      (ae_of_all _ (fun _ => ae_restrict_mem measurableSet_Ioo))
  have hI : Integrable F (σ.prod ri) := (integrable_const B).mono'
    hF.aestronglyMeasurable (hAE.mono (fun v hv => hB v ⟨mem_univ _,Ioo_subset_Icc_self hv⟩))
  have hAll (η : S) : Integrable (fun r => F (η,r)) ri := by
    have hC := hF.comp (continuous_const.prodMk continuous_id : Continuous (fun r : ℝ => (η,r)))
    have hOn : IntegrableOn (fun r : ℝ => F (η,r)) (Icc (-1) 1) :=
      hC.continuousOn.integrableOn_compact isCompact_Icc
    exact hOn.mono_set Ioo_subset_Icc_self
  exact ⟨hI,hAll⟩

end TuranConvex
