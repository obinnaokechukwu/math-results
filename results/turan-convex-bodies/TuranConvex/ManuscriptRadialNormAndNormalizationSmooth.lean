module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped ContDiff

namespace TuranConvex

/-- True smooth radial norm and spherical normalization off the origin.
The scalar square-root implementation is not exposed to subsequent
polynomial and Haar modules. -/
public theorem manuscript_radial_norm_and_normalization_smooth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ∞ω) (x : E) (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : E => ‖y‖) x ∧
    ContDiffAt ℝ n (fun y : E => ‖y‖⁻¹ • y) x := by
  have hN : ContDiffAt ℝ n (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  have hI : ContDiffAt ℝ n (fun y : E => ‖y‖⁻¹) x :=
    hN.inv (norm_ne_zero_iff.mpr hx)
  have hX : ContDiffAt ℝ n (fun y : E => y) x := contDiffAt_id
  exact ⟨hN, hI.smul hX⟩

end TuranConvex
