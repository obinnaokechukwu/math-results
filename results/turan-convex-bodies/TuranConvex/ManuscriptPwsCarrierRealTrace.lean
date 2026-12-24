module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

open Set

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_carrier_real_trace
    {d : ℕ} (A : (Fin d → ℂ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  A (fun j => (x j : ℂ))

public theorem manuscript_pws_carrier_real_trace_continuous
    {d : ℕ} (A : (Fin d → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ A univ) :
    Continuous (manuscript_pws_carrier_real_trace A) := by
  have H (j : Fin d) : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (x j : ℂ)) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j)
  exact ha.continuous.comp (continuous_pi H)

end TuranConvex
