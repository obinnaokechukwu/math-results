module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Metric
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_common_moment_Gram_positive_integral
    {d : ℕ} {I : Type*} [Fintype I]
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Continuous χ)
    (hχS : HasCompactSupport χ) (hχNonneg : ∀ x, 0 ≤ χ x)
    (hχ1 : ∀ x ∈ closedBall 0 (1/8), χ x = 1)
    (Φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (hΦ : ∀ i, Continuous (Φ i))
    (c : I → ℝ)
    (hc : ∃ x ∈ closedBall 0 (1/8), (∑ i, c i * Φ i x) ≠ 0) :
    0 < ∫ x, χ x * (∑ i, c i * Φ i x)^2 := by
  let P := fun x => ∑ i, c i * Φ i x
  let G := fun x => χ x * (P x)^2
  have hP : Continuous P :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (hΦ i))
  have hG : Continuous G := hχ.mul (hP.pow 2)
  have hGS : HasCompactSupport G := hχS.mul_right
  obtain ⟨x,hx,hPx⟩ := hc
  have hGx : G x ≠ 0 := by
    change χ x * (P x)^2 ≠ 0
    rw [hχ1 x hx,one_mul]
    exact pow_ne_zero 2 hPx
  exact hG.integral_pos_of_hasCompactSupport_nonneg_ne_zero hGS
    (fun y => mul_nonneg (hχNonneg y) (sq_nonneg (P y))) hGx

end TuranConvex
