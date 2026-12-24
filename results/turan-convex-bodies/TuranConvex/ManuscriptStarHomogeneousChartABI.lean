module
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
import TuranConvex.ManuscriptStarHomogeneousFDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap

open ContinuousLinearMap

namespace TuranConvex

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Homogeneous extension with a skinny public interface. -/
@[expose] public noncomputable def manuscriptStarHomogeneousMap (G : E → E) (x : E) : E :=
  ‖x‖ • G (‖x‖⁻¹ • x)

public theorem manuscript_star_homogeneous_map_apply (G : E → E) (x : E) :
    manuscriptStarHomogeneousMap G x = ‖x‖ • G (‖x‖⁻¹ • x) := rfl

/-- The actual linear map for the star extension, kept opaque across
modules so heavy derivative implementation is not part of the public ABI. -/
public noncomputable def manuscriptStarHomogeneousDifferential
    (G : E → E) (x : E) (L : E →L[ℝ] E) : E →L[ℝ] E :=
  let u := ‖x‖⁻¹ • x
  let n := innerSL ℝ u
  L.comp (.id ℝ E - n.smulRight u) + n.smulRight (G u)

public theorem manuscript_star_homogeneous_differential_apply
    (G : E → E) (x : E) (L : E →L[ℝ] E) (v : E) :
    let u := ‖x‖⁻¹ • x
    manuscriptStarHomogeneousDifferential G x L v =
      L (v - inner ℝ u v • u) + inner ℝ u v • G u := by
  intro u
  change L (v - innerSL ℝ u v • u) + innerSL ℝ u v • G u =
    L (v-inner ℝ u v • u) + inner ℝ u v • G u
  rw [innerSL_apply_apply]

public theorem manuscript_star_homogeneous_map_hasFDerivAt
    (G : E → E) (x : E) (hx : x ≠ 0) (L : E →L[ℝ] E)
    (hG : HasFDerivAt G L (‖x‖⁻¹ • x)) :
    HasFDerivAt (manuscriptStarHomogeneousMap G)
      (manuscriptStarHomogeneousDifferential G x L) x := by
  exact manuscript_star_homogeneous_fderiv G x hx L hG

end

end TuranConvex
