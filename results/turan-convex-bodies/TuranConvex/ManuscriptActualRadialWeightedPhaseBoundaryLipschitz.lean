module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TuranConvex.ManuscriptActualRadialPhaseUnitAndIncrement
import TuranConvex.ManuscriptRadialPowerWeightedUnitIncrementBound

open Set MeasureTheory
namespace TuranConvex

/-- True radial phase has a uniform radial Lipschitz estimate right up
to the boundary. The weighted profile uses exactly r^d and the original
Fourier phase, so the unit-mass inner layer recovers its literal trace. -/
public theorem manuscript_actual_radial_weighted_phase_boundary_lipschitz
    (d : ℕ) (κ r : ℝ) (hr : 0≤r) (hr₁ : r≤1) :
    let e := fun x : ℝ => Complex.exp (Complex.I*Complex.ofReal (κ*x))
    ‖Complex.ofReal (r^d)*e r-e 1‖ ≤ ((d:ℝ)+|κ|)*(1-r) := by
  intro e
  have hPhase : ‖e r‖=1 ∧ ‖e r-e 1‖≤|κ| * (1-r) :=
    manuscript_actual_radial_phase_unit_and_increment κ r hr₁
  exact manuscript_radial_power_weighted_unit_increment_bound d r |κ| (e r) (e 1)
    hr hr₁ hPhase.1 hPhase.2

end TuranConvex
