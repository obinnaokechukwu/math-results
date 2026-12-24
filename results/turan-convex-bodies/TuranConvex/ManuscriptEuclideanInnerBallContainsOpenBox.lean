module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Constructions

open Metric Set

namespace TuranConvex

public theorem manuscript_euclidean_inner_ball_contains_open_box (d : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin d → ℝ, (∀ i, x i ∈ Ioo (-ε) ε) →
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) ∈ closedBall 0 r := by
  let T := fun x : Fin d → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))
  have hT : Continuous T := PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  obtain ⟨ε,hε,hD⟩ := Metric.continuousAt_iff.mp hT.continuousAt r hr
  refine ⟨ε,hε,?_⟩
  intro x hx
  have hxN : ‖x‖ < ε := (pi_norm_lt_iff hε).mpr (fun i => by
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr (hx i))
  have hxD : dist x 0 < ε := by rw [dist_zero_right]; exact hxN
  have hTx : dist (T x) (T 0) < r := hD hxD
  have h0 : T 0 = 0 := rfl
  rw [h0] at hTx
  exact mem_closedBall.mpr hTx.le

end TuranConvex
