module
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import TuranConvex.ManuscriptRadialInverseNormDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul

open ContinuousLinearMap

namespace TuranConvex

/-- The actual normalization differential away from the origin. Scalar
reciprocal differentiation is sealed separately from the vector product
to keep the proof's import closure bounded. -/
public theorem manuscript_nonzero_sphere_normalization_differential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : x ≠ 0) :
    let r := ‖x‖
    let ω := r⁻¹ • x
    let n := innerSL ℝ ω
    HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (r⁻¹ • (.id ℝ E - n.smulRight ω)) x := by
  intro r ω n
  have hI : HasFDerivAt (fun y : E => ‖y‖⁻¹) (-(r^2)⁻¹ • n) x :=
    manuscript_radial_inverse_norm_differential x hx
  have hP : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (r⁻¹ • .id ℝ E+((-(r^2)⁻¹) • n).smulRight x) x :=
    hI.smul (hasFDerivAt_id x)
  have hA : r⁻¹ • .id ℝ E+((-(r^2)⁻¹) • n).smulRight x =
      r⁻¹ • (.id ℝ E - n.smulRight ω) := by
    ext v
    change r⁻¹ • v + ((-(r^2)⁻¹)*n v) • x = r⁻¹ • (v-(n v) • (r⁻¹ • x))
    have hsc : (-(r^2)⁻¹)*n v = -(r⁻¹*(n v*r⁻¹)) := by
      rw [← inv_pow,pow_two,neg_mul,mul_assoc,mul_comm (r⁻¹) (n v)]
    have hB : r⁻¹ • (n v • (r⁻¹ • x)) = (r⁻¹*(n v*r⁻¹)) • x := by
      rw [smul_smul (n v),smul_smul]
    rw [smul_sub,hB,hsc,neg_smul,sub_eq_add_neg]
  rw [← hA]
  exact hP

end TuranConvex
