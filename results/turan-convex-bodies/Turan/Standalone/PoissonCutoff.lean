module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TuranLiteralPoisson
public theorem integrable_and_integral_tendsto_of_cutoff
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {s : ℕ → Set X} {B : ℝ}
    (hf : StronglyMeasurable f) (hs : ∀ n, MeasurableSet (s n))
    (hmono : Monotone s) (hcover : ∀ x, ∃ n, x ∈ s n)
    (hfi : ∀ n, IntegrableOn f (s n) μ)
    (hB : ∀ n, (∫ x in s n, ‖f x‖ ∂μ) ≤ B) :
    Integrable f μ ∧
      Tendsto (fun n => ∫ x in s n, f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let g : X → ℝ≥0∞ := fun x => ENNReal.ofReal ‖f x‖
  let G : ℕ → X → ℝ≥0∞ := fun n => (s n).indicator g
  have hg : Measurable g := hf.norm.measurable.ennreal_ofReal
  have hG : ∀ n, Measurable (G n) := fun n => hg.indicator (hs n)
  have hGmono : Monotone G := by
    intro n m hnm x
    by_cases hxn : x ∈ s n
    · have hxm : x ∈ s m := hmono hnm hxn
      simp [G, hxn, hxm]
    · simp [G, hxn]
  have hsup : (fun x => ⨆ n, G n x) = g := by
    funext x
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases hx : x ∈ s n <;> simp [G, hx]
    · obtain ⟨n, hn⟩ := hcover x
      simpa [G, hn] using (le_iSup (fun n => G n x) n)
  have hfinite : HasFiniteIntegral f μ := by
    apply (hasFiniteIntegral_iff_norm f).2
    change (∫⁻ x, g x ∂μ) < ∞
    rw [← hsup, lintegral_iSup hG hGmono]
    have hmass : (⨆ n, ∫⁻ x, G n x ∂μ) ≤ ENNReal.ofReal B := by
      refine iSup_le fun n => ?_
      change (∫⁻ x, (s n).indicator g x ∂μ) ≤ ENNReal.ofReal B
      rw [lintegral_indicator (hs n)]
      change (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂(μ.restrict (s n))) ≤ ENNReal.ofReal B
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi n).norm
        (ae_of_all _ fun x => norm_nonneg (f x))]
      exact ENNReal.ofReal_le_ofReal (hB n)
    exact hmass.trans_lt (ENNReal.ofReal_lt_top (r := B))
  have hglobal : Integrable f μ := ⟨hf.aestronglyMeasurable, hfinite⟩
  refine ⟨hglobal, ?_⟩
  have hD := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n => (s n).indicator f) (f := f) (fun x => ‖f x‖)
    (fun n => hglobal.aestronglyMeasurable.indicator (hs n)) hglobal.norm
    (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) ?_
  · simpa only [integral_indicator, hs] using hD
  · refine ae_of_all _ fun x => ?_
    obtain ⟨n, hn⟩ := hcover x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (indicator_of_mem (hmono hm hn) f).symm
end TuranLiteralPoisson
