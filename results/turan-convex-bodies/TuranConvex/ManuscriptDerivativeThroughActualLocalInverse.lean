module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Banach

open Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace TuranConvex

/-- Transfer a literal differential through a smooth chart using the stock
local inverse theorem. The identity is on the same physical composed
functions; the coefficient is characterized by its exact pullback. -/
public theorem manuscript_derivative_through_actual_local_inverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : E → E) (R g : E → ℝ) (x : E) (A : E →L[ℝ] E) (n : E →L[ℝ] ℝ)
    (hC : ContDiffAt ℝ 1 T x) (hT : HasFDerivAt T A x) (hA : Function.Bijective A)
    (hR : HasFDerivAt R n x) (hSame : ∀ y : E, g (T y) = R y) :
    ∃ q : E →L[ℝ] ℝ, HasFDerivAt g q (T x) ∧ q.comp A = n := by
  let e : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA.1)
      (LinearMap.range_eq_top.mpr hA.2)
  have he : (e : E →L[ℝ] E) = A := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hTs : HasStrictFDerivAt T (e : E →L[ℝ] E) x := by
    rw [he]
    exact hC.hasStrictFDerivAt hT one_ne_zero
  let inv := hTs.localInverse T e x
  let q : E →L[ℝ] ℝ := n.comp (e.symm : E →L[ℝ] E)
  have hRx : HasFDerivAt R n (inv (T x)) := by
    have h0 : inv (T x) = x := hTs.localInverse_apply_image
    rwa [h0]
  have hD : HasFDerivAt (R ∘ inv) q (T x) :=
    hRx.comp (T x) hTs.to_localInverse.hasFDerivAt
  refine ⟨q,hD.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hTs.eventually_right_inverse] with y hy
    calc
      g y = g (T (inv y)) := congrArg g hy.symm
      _ = (R ∘ inv) y := hSame _
  · ext v
    change n (e.symm (A v)) = n v
    rw [← he]
    exact congrArg n (e.symm_apply_apply v)

end TuranConvex
