module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualInnerRadialCutoffBasicRows
import TuranConvex.ManuscriptUnitRadialCutoffBulkErrorOfRows

open Set MeasureTheory
namespace TuranConvex

/-- Genuine numerator convergence for the inner gauge boundary layer.
Since the actual cutoff differs from one only in the final radial
interval of length ε, the error is at most M ε. This uniform error
is the bulk half of the physical boundary flux limit. -/
public theorem manuscript_actual_inner_radial_cutoff_bulk_error
    (f : ℝ → ℂ) (hf : Continuous f) (ε M : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 0 ≤ M)
    (hBound : ∀ r ∈ Ioc (0:ℝ) 1, ‖f r‖ ≤ M) :
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    ‖(∫ r in Ioc (0:ℝ) 1, C r • f r) -
      (∫ r in Ioc (0:ℝ) 1, f r)‖ ≤ M*ε := by
  intro C
  obtain ⟨hCc,hCL,hC01⟩ := manuscript_actual_inner_radial_cutoff_basic_rows ε hε
  exact manuscript_unit_radial_cutoff_bulk_error_of_rows f hf C hCc ε M hε hε₁ hM hCL hC01 hBound

end TuranConvex
