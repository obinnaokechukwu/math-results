module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptUnitHalfspaceBodyFromBounds
import TuranConvex.ManuscriptActualPolynomialSupportFieldBounds

open Set Metric

namespace TuranConvex

/-- The literal even-polynomial half-space body has an actual unit-ball
sandwich and is compact, symmetric, convex and full dimensional. The
support supremum and attained normal map are proved separately. -/
public theorem manuscript_actual_polynomial_halfspace_body
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ z : Fin d → ℝ, MvPolynomial.eval (fun i => -z i) P = MvPolynomial.eval z P) :
    let E := EuclideanSpace ℝ (Fin d)
    let S := sphere (0:E) 1
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let h := fun (s : ℝ) (θ : E) => 1+s*p θ
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h s θ.val}
    ∃ B : ℝ, 0 ≤ B ∧ (∀ θ : S, |p θ.val| ≤ B) ∧
      ∀ s : ℝ, |s| * B ≤ 1/2 →
        (∀ θ : S, 1/2 ≤ h s θ.val ∧ h s θ.val ≤ 2) ∧
        IsCompact (K s) ∧ Convex ℝ (K s) ∧ (∀ x ∈ K s, -x ∈ K s) ∧
        (interior (K s)).Nonempty ∧
        closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 := by
  intro E S p h K
  obtain ⟨hEven,B,hB,hP,hBounds⟩ := manuscript_actual_polynomial_support_field_bounds d P he
  refine ⟨B,hB,hP,?_⟩
  intro s hs
  refine ⟨hBounds s hs,?_⟩
  exact manuscript_unit_halfspace_body_from_bounds
    (h s) (hEven s) (fun x hx => hBounds s hs ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩)

end TuranConvex
