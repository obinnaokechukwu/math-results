module
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.CompareShapeVariationTangentWedgeCoordinateBound

public section
open scoped BigOperators

namespace TuranConvex

/-- The actual Euclidean squared norm of a tangent error is controlled by
the finitely many coordinate-plane errors, with their original signs. -/
theorem compareShapeVariation_tangentWedge_euclideanNormSq
    (d : ℕ) (x g : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (hx : ‖x‖ = 1) (ht : inner ℝ x g = 0)
    (hplane : ∀ i k, |x k * g i - x i * g k| ≤ ε) :
    ‖g‖ ^ 2 ≤ (d : ℝ) * ((d : ℝ) * ε) ^ 2 := by
  have hsum : (∑ k : Fin d, (x k) ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq x, hx, one_pow]
  have htan : (∑ k : Fin d, x k * g k) = 0 := by
    calc
      _ = ∑ k : Fin d, inner ℝ (x k) (g k) := by simp only [Real.inner_apply]
      _ = inner ℝ x g := (PiLp.inner_apply x g).symm
      _ = 0 := ht
  have hcoords (k : Fin d) : |x k| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hx] using PiLp.norm_apply_le x k
  have hi (k : Fin d) : |g k| ≤ (d : ℝ) * ε := by
    simpa only [Fintype.card_fin] using
      compareShapeVariation_tangentWedge_coordinateBound x.ofLp g.ofLp ε
        hsum htan hcoords hplane k
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, ((d : ℝ) * ε) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g k)) (hi k) 2
    _ = _ := by simp

end TuranConvex
