module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TuranConvex.ManuscriptRadialNormDifferential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

open ContinuousLinearMap

namespace TuranConvex

/-- Differentiate the literal reciprocal norm using the already verified
radial norm derivative. The scalar inverse calculus is isolated from
the vector product derivative. -/
public theorem manuscript_radial_inverse_norm_differential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : x ≠ 0) :
    let r := ‖x‖
    let n := innerSL ℝ (r⁻¹ • x)
    HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(r^2)⁻¹ • n) x := by
  intro r n
  have hN : HasFDerivAt (fun y : E => ‖y‖) n x := manuscript_radial_norm_differential x hx
  exact (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x hN

end TuranConvex
