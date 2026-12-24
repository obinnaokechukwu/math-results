module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import TuranConvex.ManuscriptActualCutoffDifferentiableCompactSupportFromGauge
import TuranConvex.ManuscriptActualCutoffDirectionalRowFromDerivativeData

open Set Metric Filter
open scoped Topology
namespace TuranConvex

/-- Actual cutoff differentiation, compact support, and physical directional
row before the separate measured integrability argument. -/
public theorem manuscript_actual_cutoff_directional_rows_from_gauge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hCpt : IsCompact K) (hConv : Convex ℝ K) (hNhd : K ∈ 𝓝 (0:E))
    (T : E → E) (hTsur : Function.Surjective T) (hT₀ : T 0=0)
    (hGaugeEq : ∀ x : E, gauge K (T x)=‖x‖)
    (h : E → ℝ)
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
    (∀ y : E, y ∉ K → fderiv ℝ F y θ = 0) ∧
    ∀ x : E, x ≠ 0 →
      let u := ‖x‖⁻¹ • x
      fderiv ℝ F (T x) θ =
        e (T x) * (ζ*Complex.ofReal (C ‖x‖) -
          Complex.ofReal (D ‖x‖ * ((h u)⁻¹ * inner ℝ u θ))) := by
  intro ζ e C D F
  obtain ⟨hFD,hFC,hOut⟩ :=
    manuscript_actual_cutoff_differentiable_compact_support_from_gauge
      K hCpt hConv hNhd T hTsur hT₀ h hgd θ t ε hε hε₁
  obtain ⟨hCD,_,_,_,_,_,_⟩ :=
    manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁.le
  have hCD' : ∀ r : ℝ, HasDerivAt C (-D r) r := hCD
  have hRow := manuscript_actual_cutoff_directional_row_from_derivative_data
    K T hGaugeEq h hgd θ hθN t ε hFD hCD'
  exact ⟨hFD,hFC,hOut,hRow⟩

end TuranConvex
