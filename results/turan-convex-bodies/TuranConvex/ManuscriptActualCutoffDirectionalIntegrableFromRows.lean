module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TuranConvex.ManuscriptActualCutoffDirectionalNormBoundFromRows
import TuranConvex.ManuscriptActualCompactSupportBoundedDirectionalDerivativeIntegrable

open Set Metric MeasureTheory Filter
open scoped Topology
namespace TuranConvex

/-- The measured integrability of the actual cutoff directional derivative,
using the authentic pointwise row, positive height, and compact support. -/
public theorem manuscript_actual_cutoff_directional_integrable_from_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : E → E) (hTsur : Function.Surjective T) (hT₀ : T 0=0)
    (h : E → ℝ) (hHeight : ∀ u : E, ‖u‖=1 → (1/2:ℝ)≤h u)
    (θ : E) (hθN : ‖θ‖=1) (t ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (F : E → ℂ) (hFC : HasCompactSupport F) :
    let ζ := Complex.I * Complex.ofReal (-t/h θ)
    let e := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ y))
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹ * deriv Real.smoothTransition ((1-r)/ε)
    (∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ)))) →
    Integrable (fun y : E => fderiv ℝ F y θ) := by
  intro ζ e C D hRow
  obtain ⟨M₀,_,hNorm⟩ :=
    manuscript_actual_cutoff_directional_norm_bound_from_rows
      T hTsur hT₀ h hHeight θ hθN t ε hε hε₁ F hRow
  exact manuscript_actual_compact_support_bounded_directional_derivative_integrable
    F θ hFC (‖fderiv ℝ F 0 θ‖+‖ζ‖+2*M₀) hNorm

end TuranConvex
