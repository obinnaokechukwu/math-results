module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TuranConvex.ManuscriptRadialNormDifferential
import TuranConvex.ManuscriptNonzeroSphereNormalizationDifferential

open ContinuousLinearMap

namespace TuranConvex

/-- The actual off-origin derivative of the homogeneous extension. The
radial norm differential and the differentially scaled normalization
are computed in independently checked inputs. -/
public theorem manuscript_star_homogeneous_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E → E) (x : E) (hx : x ≠ 0) (L : E →L[ℝ] E)
    (hG : HasFDerivAt G L (‖x‖⁻¹ • x)) :
    let ω := ‖x‖⁻¹ • x
    let n := innerSL ℝ ω
    HasFDerivAt (fun y : E => ‖y‖ • G (‖y‖⁻¹ • y))
      (L.comp (.id ℝ E - n.smulRight ω) + n.smulRight (G ω)) x := by
  intro ω n
  let P : E →L[ℝ] E := .id ℝ E - n.smulRight ω
  have hN : HasFDerivAt (fun y : E => ‖y‖) n x :=
    manuscript_radial_norm_differential x hx
  have hU : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y) (‖x‖⁻¹ • P) x :=
    manuscript_nonzero_sphere_normalization_differential x hx
  have hC : HasFDerivAt (fun y : E => G (‖y‖⁻¹ • y)) (L.comp (‖x‖⁻¹ • P)) x :=
    hG.comp (f := fun y : E => ‖y‖⁻¹ • y) x hU
  have hA : ‖x‖ • L.comp (‖x‖⁻¹ • P) = L.comp P := by
    ext v
    change ‖x‖ • L (‖x‖⁻¹ • P v) = L (P v)
    rw [map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have hh : HasFDerivAt (fun y : E => ‖y‖ • G (‖y‖⁻¹ • y))
      (‖x‖ • L.comp (‖x‖⁻¹ • P) + n.smulRight (G ω)) x := hN.smul hC
  rw [hA] at hh
  exact hh

end TuranConvex
