module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerAnalyticRows
import TuranConvex.ManuscriptUnitRadialDerivativeMassFromFTC

open Set MeasureTheory Filter
open scoped Topology
namespace TuranConvex

/-- The exact inner radial cutoff and its normalized positive
boundary-layer derivative, on the same interval and real Lebesgue
measure as the original physical flux formula. -/
public theorem manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC
    (ε : ℝ) (hε : 0<ε) (hε₁ : ε≤1) :
    let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    (∀ r : ℝ, HasDerivAt C (-D r) r) ∧
      Continuous D ∧
      (∀ r : ℝ, 0≤D r) ∧
      (∀ r : ℝ, r∉Icc (1-ε) 1 → D r=0) ∧
      (∀ r : ℝ, r≤1-ε → C r=1) ∧
      (∀ r : ℝ, 1≤r → C r=0) ∧
      (∫ r in Ioc (0:ℝ) 1, D r)=1 := by
  intro C D
  obtain ⟨hCD,hDC,hPos,hZero,hLeft,hRight⟩ :=
    manuscript_actual_inner_smooth_radial_boundary_layer_analytic_rows ε hε
  have hC0 : C 0=1 := hLeft 0 (sub_nonneg.mpr hε₁)
  have hC1 : C 1=0 := hRight 1 le_rfl
  have hMass : (∫ r in Ioc (0:ℝ) 1, D r)=1 :=
    manuscript_unit_radial_derivative_mass_from_FTC C D hCD hDC hC0 hC1
  exact ⟨hCD,hDC,hPos,hZero,hLeft,hRight,hMass⟩

end TuranConvex
