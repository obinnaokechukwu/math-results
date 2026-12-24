module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact

open Set Metric
open scoped ContDiff

namespace TuranConvex

/-- The exact ambient polynomial in the support-path lemma is smooth at every
finite order in the literal Euclidean coordinates. -/
public theorem manuscript_actual_polynomial_ambient_smooth
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) => MvPolynomial.eval x.ofLp P) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcoord (i : Fin d) : ContDiff ℝ n (fun x : E => x i) := by
    have h : ContDiff ℝ n (EuclideanSpace.proj i : E →L[ℝ] ℝ) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    rw [EuclideanSpace.coe_proj] at h
    exact h
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ n (fun _ : E => r))
  | add P R hP hR =>
    have heq : (fun x : E => MvPolynomial.eval x.ofLp (P + R)) =
        ((fun x : E => MvPolynomial.eval x.ofLp P) +
          (fun x : E => MvPolynomial.eval x.ofLp R)) := by
      funext x
      simp only [map_add, Pi.add_apply]
    rw [heq]
    exact hP.add hR
  | mul_X P i hP =>
    have heq : (fun x : E => MvPolynomial.eval x.ofLp (P * MvPolynomial.X i)) =
        ((fun x : E => MvPolynomial.eval x.ofLp P) * (fun x : E => x i)) := by
      funext x
      simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    rw [heq]
    exact hP.mul (hcoord i)

/-- Genuine uniform quadratic first-order remainder for the manuscript's
ambient support polynomial. Both the points and their connecting chord
lie in the closed unit ball. No Taylor-remainder constant is supplied. -/
public theorem manuscript_actual_polynomial_ambient_quadratic_remainder
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    ∃ L N : ℝ, 0 ≤ L ∧ 0 ≤ N ∧
      (∀ x : E, ‖x‖ ≤ 1 → ‖fderiv ℝ p x‖ ≤ N) ∧
      ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        |p y-p x-(fderiv ℝ p x) (y-x)| ≤ L*‖y-x‖^2 := by
  intro E p
  let B := closedBall (0:E) 1
  have hc : Convex ℝ B := convex_closedBall _ _
  have hk : IsCompact B := isCompact_closedBall _ _
  have h₂ : ContDiff ℝ 2 p := manuscript_actual_polynomial_ambient_smooth d P 2
  have h₁ : ContDiff ℝ 1 (fderiv ℝ p) := h₂.fderiv_right (by decide)
  have hDiff : Differentiable ℝ p := h₂.differentiable (by decide)
  have hDiff' : Differentiable ℝ (fderiv ℝ p) := h₁.differentiable (by decide)
  have hNcont : Continuous (fun x : E => ‖fderiv ℝ p x‖) := h₁.continuous.norm
  have hLcont : Continuous (fun x : E => ‖fderiv ℝ (fderiv ℝ p) x‖) :=
    (h₁.continuous_fderiv (by decide)).norm
  obtain ⟨L,hL⟩ := (hk.image hLcont).bddAbove
  obtain ⟨N,hN⟩ := (hk.image hNcont).bddAbove
  let L₀ := max L 0
  let N₀ := max N 0
  have hB (z : E) (hz : ‖z‖ ≤ 1) : z ∈ B := by
    simpa only [B,mem_closedBall,dist_zero_right] using hz
  refine ⟨L₀,N₀,le_max_right _ _,le_max_right _ _,?_,?_⟩
  · intro x hx
    exact (hN ⟨x,hB x hx,rfl⟩).trans (le_max_left _ _)
  · intro x y hx hy
    have hxB := hB x hx
    have hyB := hB y hy
    have hGrad (z : E) (hz : z ∈ B) : ‖fderiv ℝ p z-fderiv ℝ p x‖ ≤ L₀*‖z-x‖ :=
      hc.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hDiff' w)
        (fun w hw => (hL ⟨w,hw,rfl⟩).trans (le_max_left _ _)) hxB hz
    have hChord (z : E) (hz : z ∈ segment ℝ x y) :
        ‖fderiv ℝ p z-fderiv ℝ p x‖ ≤ L₀*‖y-x‖ :=
      (hGrad z (hc.segment_subset hxB hyB hz)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) (le_max_right _ _))
    have he := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hDiff z) hChord (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [Real.norm_eq_abs, mul_assoc, ← pow_two] at he
    exact he

end TuranConvex
