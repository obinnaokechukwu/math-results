module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptActualInnerRadialCutoffBulkError

open Set MeasureTheory
namespace TuranConvex

/-- Actual radial bulk estimate after multiplying by the scalar angular
weight; the physical fibre later supplies the same real weight. -/
public theorem manuscript_actual_weighted_inner_bulk_pointwise
    (a : ℝ) (f : ℝ → ℂ) (hf : Continuous f)
    (hBound : ∀ r ∈ Ioc (0:ℝ) 1, ‖f r‖≤1)
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    ‖(∫ r : ℝ, a • (C r • f r) ∂ν)-
      (∫ r : ℝ, a • f r ∂ν)‖≤ε*|a| := by
  intro ν C
  rw [integral_smul,integral_smul,← smul_sub,norm_smul,Real.norm_eq_abs,mul_comm ε]
  have hRad := manuscript_actual_inner_radial_cutoff_bulk_error
    f hf ε 1 hε hε₁ zero_le_one hBound
  have hRad' : ‖(∫ r : ℝ, C r • f r ∂ν) -
      (∫ r : ℝ, f r ∂ν)‖ ≤ ε := by
    simpa only [one_mul] using hRad
  exact mul_le_mul_of_nonneg_left hRad' (abs_nonneg _)

end TuranConvex
