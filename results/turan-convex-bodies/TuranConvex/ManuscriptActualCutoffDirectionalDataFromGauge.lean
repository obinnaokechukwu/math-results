module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TuranConvex.ManuscriptActualCutoffDirectionalRowsFromGauge
import TuranConvex.ManuscriptActualCutoffDirectionalIntegrableFromRows

open Set Metric MeasureTheory Filter
open scoped Topology
namespace TuranConvex

/-- Independent physical cutoff differentiation on one literal body.
The input chart is required to be onto and to give its actual gauge
and actual differential, as produced by the finite star geometry.
The result is a compactly supported actual directional derivative,
suitable for true Haar axis FTC; no surface integral is assumed. -/
public theorem manuscript_actual_cutoff_directional_data_from_gauge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (K : Set E) (hCpt : IsCompact K) (hConv : Convex ℝ K) (hNhd : K ∈ 𝓝 (0:E))
    (T : E → E) (hTsur : Function.Surjective T) (hT₀ : T 0=0)
    (hGaugeEq : ∀ x : E, gauge K (T x)=‖x‖)
    (h : E → ℝ) (hHeight : ∀ u : E, ‖u‖=1 → (1/2:ℝ)≤h u)
    (hgd : ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      HasFDerivAt (gauge K) ((h u)⁻¹ • innerSL ℝ u) (T x))
    (θ : E) (hθN : ‖θ‖=1) (t ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    let ζ := Complex.I * Complex.ofReal (-t/h θ)
    let e := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ y))
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹ * deriv Real.smoothTransition ((1-r)/ε)
    let F := fun y : E => e y * Complex.ofReal (C (gauge K y))
    Differentiable ℝ F ∧ HasCompactSupport F ∧
    Integrable (fun y : E => fderiv ℝ F y θ) ∧
    (∀ y : E, y ∉ K → fderiv ℝ F y θ = 0) ∧
    ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ))) := by
  intro ζ e C D F
  obtain ⟨hFD,hFC,hOut,hRow⟩ := manuscript_actual_cutoff_directional_rows_from_gauge
    K hCpt hConv hNhd T hTsur hT₀ hGaugeEq h hgd θ hθN t ε hε hε₁
  have hI : Integrable (fun y : E => fderiv ℝ F y θ) :=
    manuscript_actual_cutoff_directional_integrable_from_rows
      T hTsur hT₀ h hHeight θ hθN t ε hε hε₁ F hFC hRow
  exact ⟨hFD,hFC,hI,hOut,hRow⟩

end TuranConvex
