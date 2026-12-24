module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

namespace TuranConvex

/-- Sharp radial tube inequality in scalar form.  In the radial application,
p and q are the norms of the real and imaginary Euclidean vectors and
r is their real inner product.  The conclusion is branch independent. -/
public theorem manuscript_radial_root_imaginary_bound
    (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : |r| ≤ p*q)
    (u w : ℂ) (hw : u^2 = w)
    (hre : w.re = p^2-q^2) (him : w.im = 2*r) :
    |u.im| ≤ q := by
  have hr₂ : r^2 ≤ (p*q)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg r) (mul_nonneg hp hq)).2 hr
  have hw₂ : ‖w‖^2 ≤ (p^2+q^2)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith only [hr₂]
  have hwb : ‖w‖ ≤ p^2+q^2 :=
    (sq_le_sq₀ (norm_nonneg w) (add_nonneg (sq_nonneg p) (sq_nonneg q))).mp hw₂
  have hnorm : ‖w‖ = ‖u‖^2 := by
    rw [← hw, pow_two u, Complex.norm_mul, pow_two ‖u‖]
  have hure : u.re*u.re-u.im*u.im = p^2-q^2 := by
    have h := congrArg Complex.re hw
    rw [pow_two, Complex.mul_re, hre] at h
    exact h
  have hus : ‖u‖^2 = u.re^2 + u.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hi : u.im^2 ≤ q^2 := by
    nlinarith only [hwb, hnorm, hure, hus]
  apply (sq_le_sq₀ (abs_nonneg u.im) hq).mp
  simpa only [sq_abs] using hi

end TuranConvex
