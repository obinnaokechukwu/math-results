module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TuranConvex.ManuscriptActualInnerSmoothRadialBoundaryLayerFromFTC
import TuranConvex.ManuscriptUnitRadialLayerLipschitzOfRows

open Set MeasureTheory

namespace TuranConvex

/-- Actual boundary-layer error, for the true normalized inner cutoff.
It is uniform in any further angular parameter having the same radial
Lipschitz constant. Consequently the boundary limit will not require
a guessed surface measure or an angular convergence assumption. -/
public theorem manuscript_actual_inner_radial_layer_lipschitz_limit
    (f : ℝ → ℂ) (hf : Continuous f) (ε L : ℝ)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L)
    (hLip : ∀ r ∈ Icc (1-ε) 1, ‖f r-f 1‖ ≤ L*(1-r)) :
    let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
    ‖(∫ r in Ioc (0:ℝ) 1, D r • f r)-f 1‖ ≤ L*ε := by
  intro D
  obtain ⟨_,hC,hPos,hZ,_,_,hMass⟩ := manuscript_actual_inner_smooth_radial_boundary_layer_from_FTC ε hε hε₁
  exact manuscript_unit_radial_layer_lipschitz_of_rows f hf ε L hL hLip D hC hPos hZ hMass

end TuranConvex
