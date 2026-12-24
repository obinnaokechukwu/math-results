module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import TuranConvex.CompareShapeVariationIntrinsicDerivativeComposition

public section
namespace TuranConvex

theorem compareShapeVariation_unitSphereCurve_intrinsicChain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ → E) (t : ℝ) (v g : E) (F : E → ℝ)
    (hc : HasDerivAt c v t) (hunit : ∀ s, ‖c s‖ = 1)
    (hg : inner ℝ g (c t) = 0)
    (P : E →L[ℝ] LinearMap.ker ((innerSL ℝ (c t)).toLinearMap))
    (hP : ∀ w : E, (P w : E) = w - inner ℝ (c t) w • c t)
    (hF : HasFDerivAt
      (fun z : LinearMap.ker ((innerSL ℝ (c t)).toLinearMap) =>
        F ((z : E) + Real.sqrt (1-‖(z : E)‖^2) • c t))
      ((innerSL ℝ g).comp (LinearMap.ker ((innerSL ℝ (c t)).toLinearMap)).subtypeL) 0) :
    HasDerivAt (fun s => F (c s)) (inner ℝ g v) t := by
  let N : E → ℝ := fun y => F (‖y‖⁻¹ • y)
  have hN : HasFDerivAt N (innerSL ℝ g) (c t) :=
    compareShapeVariation_intrinsicChart_derivativeOfRadialExtension
      (c t) g F (hunit t) hg P hP hF
  have hD : HasDerivAt (fun s => N (c s)) (inner ℝ g v) t :=
    HasFDerivAt.comp_hasDerivAt t hN hc
  have heq : (fun s => N (c s)) = (fun s => F (c s)) := by
    funext s
    change F (‖c s‖⁻¹ • c s) = F (c s)
    rw [hunit s, inv_one, one_smul]
  rw [heq] at hD
  exact hD

end TuranConvex
