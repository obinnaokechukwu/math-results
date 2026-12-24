module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped ContDiff

namespace TuranConvex

/-- Original compact complex C¹ derivative integral zero (extracted unchanged from the actual scalar latitude IBP proof). -/
public theorem manuscript_compact_line_derivative_integral_zero
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ t : ℝ, deriv f t) = 0 := by
  obtain ⟨R,_,hClosed⟩ := hc.isBounded.subset_closedBall_lt (0:ℝ) (0:ℝ)
  let b := R+1
  have hInside (t : ℝ) (ht : t ∈ tsupport f) : -b < t ∧ t < b := by
    have ha : |t| ≤ R := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hClosed ht
    have hab := abs_le.mp ha
    change -(R+1) < t ∧ t < R+1
    constructor <;> linarith only [hab.1,hab.2]
  have h₁ : f (-b) = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => (lt_irrefl (-b)) (hInside (-b) ht).1)
  have h₂ : f b = 0 := image_eq_zero_of_notMem_tsupport
    (fun ht => (lt_irrefl b) (hInside b ht).2)
  have hSub : Function.support (deriv f) ⊆ Ioc (-b) b := by
    intro t ht
    have hu : t ∈ tsupport f := tsupport_deriv_subset (subset_tsupport _ ht)
    have hTb := hInside t hu
    exact ⟨hTb.1,hTb.2.le⟩
  have hCont : Continuous (deriv f) := hf.continuous_deriv (by decide)
  have hD : Differentiable ℝ f := hf.differentiable (by decide)
  have hFTC : (∫ t in -b..b, deriv f t) = f b-f (-b) :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hD t) (hCont.intervalIntegrable (-b) b)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hSub,hFTC,h₁,h₂,sub_self]

end TuranConvex
