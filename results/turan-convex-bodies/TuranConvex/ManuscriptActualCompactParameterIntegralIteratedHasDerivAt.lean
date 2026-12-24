module

public import TuranConvex.ManuscriptActualCompactParameterIntegralIteratedDeriv
import TuranConvex.ManuscriptIteratedRealParamPartialJoint
import TuranConvex.ManuscriptCompactMeasuredSectionIntegralHasDerivAt

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff
namespace TuranConvex

/-- Genuine derivative of the j-th actual compact measured
parameter jet. This is an independent companion to the exact
iterated-integral identity, not a false inference that continuity
implies differentiability of a totalized derivative. -/
public theorem manuscript_actual_compact_parameter_integral_iterated_hasDerivAt
    {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (g : Y → E) (hg : Continuous g)
    (K₀ : Set E) (hK₀ : IsCompact K₀) (hAE : ∀ᵐ y ∂μ, g y∈K₀)
    (f : ℝ × E → F) (hf : ∀ n : ℕ, ContDiff ℝ n f) (j : ℕ) (s : ℝ) :
    let Pf := fun u : ℝ => ∫ y, f (u,g y) ∂μ
    HasDerivAt (iteratedDeriv j Pf) (iteratedDeriv (j+1) Pf s) s := by
  intro Pf
  obtain ⟨J,hJ,hJEq⟩ := manuscript_iterated_real_param_partial_joint f hf j
  have hCore := manuscript_actual_compact_parameter_integral_iterated_deriv μ g hg K₀ hK₀ hAE f hf j
  let J' := manuscriptRealParamPartial J
  have hJ' : Continuous J' :=
    (manuscript_real_param_partial_contDiff 0 J (by
      simpa only [zero_add,Nat.cast_one] using hJ 1)).continuous
  have hPoint (u : ℝ) (y : Y) :
      HasDerivAt (fun v : ℝ => J (v,g y)) (J' (u,g y)) u := by
    have hD : DifferentiableAt ℝ J (u,g y) := (hJ 1).differentiable one_ne_zero _
    change HasDerivAt _ (manuscriptRealParamPartial J (u,g y)) u
    rw [manuscript_real_param_partial_eq_deriv _ _ _ hD]
    exact (hD.comp u (differentiableAt_id.prodMk (differentiableAt_const (g y)))).hasDerivAt
  have hI : Integrable (fun y => J (s,g y)) μ :=
    (hCore.2.2 s).congr (Filter.Eventually.of_forall (fun y => hJEq s (g y)))
  have hD := manuscript_compact_measured_section_integral_hasDerivAt
    μ g hg K₀ hK₀ hAE J J' (hJ 0).continuous hJ' hPoint s hI
  have hEq : iteratedDeriv j Pf=(fun u : ℝ => ∫ y, J (u,g y) ∂μ) := by
    funext u
    exact (hCore.1 u).trans (integral_congr_ae (Filter.Eventually.of_forall (fun y => hJEq u (g y))))
  have hDer : HasDerivAt (iteratedDeriv j Pf) (∫ y, J' (s,g y) ∂μ) s := by
    rw [hEq]
    exact hD
  rw [iteratedDeriv_succ,hDer.deriv]
  exact hDer

end TuranConvex
