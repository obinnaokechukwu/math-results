module
public import TuranConvex.ManuscriptActualComplexAndRealTuranMasses
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_original_compact_complex_turan_masses_bounded
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
    BddAbove (manuscriptComplexTuranMasses K) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let S := (2 : ℝ) • K
  have hS : IsCompact S := hK.image (continuous_const_smul (2 : ℝ))
  rw [manuscript_actual_complex_and_real_turan_masses_eq K hK]
  refine ⟨μ.real S,?_⟩
  rintro I ⟨f,hf,hMass⟩
  have hc := manuscript_turan_admissible_has_compact_support K hK f hf
  obtain ⟨hfc,hPD,hf0,hSupp⟩ := hf
  have hfI : Integrable f μ := hfc.integrable_of_hasCompactSupport hc
  have hOne (x : E) : f x ≤ 1 :=
    (le_abs_self _).trans ((manuscript_real_positive_definite_even_abs_le_one f hPD hf0).2 x)
  have hInd : Integrable (S.indicator (fun _ : E => (1 : ℝ))) μ :=
    (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const (hS.measure_lt_top (μ := μ)).ne)
  have hF : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx]
      by_contra hn
      have hfne : f x ≠ 0 := ne_comm.mp hn
      exact hx (hSupp (Function.mem_support.mpr hfne))
  have hLe : f ≤ S.indicator (fun _ : E => (1 : ℝ)) := by
    rw [← hF]
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact hOne x
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  have H := integral_mono hfI hInd (fun x => hLe x)
  rw [integral_indicator hS.measurableSet,integral_const] at H
  simp only [smul_eq_mul,mul_one] at H
  change (∫ x, f x ∂μ) ≤ (μ.restrict S).real univ at H
  have hRestr : (μ.restrict S).real univ = μ.real S := by
    rw [measureReal_def,Measure.restrict_apply_univ,measureReal_def]
  rw [hRestr] at H
  exact hMass ▸ H

end TuranConvex
