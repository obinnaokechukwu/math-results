module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

public section
open Metric

namespace TuranConvex

/-- Chordal cut estimates for the actual spherical zonal polynomial kernel. -/
theorem compareShapeVariation_zonalKernel_chordalBounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : sphere (0:E) 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) :
    let k := ((1+inner ℝ (x:E) (y:E))/2)^n
    0 ≤ k ∧ k ≤ 1 ∧
      (δ ≤ dist (x:E) (y:E) → k ≤ (1-δ^2/4)^n) ∧
      (dist (x:E) (y:E) ≤ δ/2 → (1-δ^2/16)^n ≤ k) := by
  let z := (1+inner ℝ (x:E) (y:E))/2
  change 0 ≤ z^n ∧ z^n ≤ 1 ∧
    (δ ≤ dist (x:E) (y:E) → z^n ≤ (1-δ^2/4)^n) ∧
    (dist (x:E) (y:E) ≤ δ/2 → (1-δ^2/16)^n ≤ z^n)
  have hx : ‖(x:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using x.property
  have hy : ‖(y:E)‖ = 1 := by
    simpa only [mem_sphere,dist_eq_norm,sub_zero] using y.property
  have hxy : |inner ℝ (x:E) (y:E)| ≤ 1 := by
    simpa only [hx,hy,one_mul] using abs_real_inner_le_norm (x:E) (y:E)
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith only [(abs_le.mp hxy).1]
  have hz1 : z ≤ 1 := by dsimp only [z]; linarith only [(abs_le.mp hxy).2]
  have hz : z = 1-(dist (x:E) (y:E))^2/4 := by
    rw [dist_eq_norm,norm_sub_sq_real,hx,hy]
    dsimp only [z]
    linarith only
  refine ⟨pow_nonneg hz0 _,pow_le_one₀ hz0 hz1,?_,?_⟩
  · intro hout
    have hpow : δ^2 ≤ (dist (x:E) (y:E))^2 := pow_le_pow_left₀ hδ.le hout 2
    exact pow_le_pow_left₀ hz0 (by linarith only [hz,hpow]) _
  · intro hin
    have hpow : (dist (x:E) (y:E))^2 ≤ (δ/2)^2 :=
      pow_le_pow_left₀ dist_nonneg hin 2
    have hδsq : δ^2 ≤ 1 := pow_le_one₀ hδ.le hδ1.le
    have hlow : 0 ≤ 1-δ^2/16 := by linarith only [hδsq]
    exact pow_le_pow_left₀ hlow (by nlinarith only [hz,hpow]) _

end TuranConvex
