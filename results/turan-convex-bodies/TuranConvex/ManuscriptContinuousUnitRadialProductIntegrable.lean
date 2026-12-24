module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
namespace TuranConvex

/-- The literal radial cutoff in product measure, not a formal iterated
integration assumption. A jointly continuous amplitude is integrable
on the true unit cutoff with finite angular measure. -/
public theorem manuscript_continuous_unit_radial_product_integrable
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
    (σ : Measure S) [IsFiniteMeasure σ]
    (f : S × ℝ → ℂ) (hf : Continuous f) :
    Integrable f (σ.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))) := by
  let J := Ioc (0:ℝ) 1
  let C := (univ : Set S) ×ˢ Icc (0:ℝ) 1
  have hC : IsCompact C := isCompact_univ.prod isCompact_Icc
  have hI : IntegrableOn f C (σ.prod (volume : Measure ℝ)) :=
    hf.continuousOn.integrableOn_compact hC
  have hSub : (univ : Set S) ×ˢ J ⊆ C :=
    fun _ hp => ⟨hp.1,Ioc_subset_Icc_self hp.2⟩
  have hIoc := hI.mono_set hSub
  have hStock : σ.prod ((volume : Measure ℝ).restrict J) =
      (σ.prod (volume : Measure ℝ)).restrict ((univ : Set S) ×ˢ J) :=
    by simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := σ) (ν := (volume : Measure ℝ)) (univ : Set S) J)
  rw [hStock]
  exact hIoc

end TuranConvex
