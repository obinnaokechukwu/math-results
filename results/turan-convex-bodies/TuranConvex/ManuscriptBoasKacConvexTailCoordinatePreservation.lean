module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_boaskac_closed_convex_tail_limit_preserves_complex_coordinate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ → E) (x : E)
    (hx : ∀ A : Set E, IsClosed A → Convex ℝ A →
      (∀ᶠ n in atTop, p n ∈ A) → x ∈ A)
    (L : E →L[ℝ] ℂ) (c : ℂ)
    (hc : Tendsto (fun n => L (p n)) atTop (𝓝 c)) :
    L x = c := by
  apply dist_eq_zero.mp
  by_contra h
  have hpos : 0 < dist (L x) c := lt_of_le_of_ne dist_nonneg (Ne.symm h)
  let ε := dist (L x) c / 2
  have hε : 0 < ε := half_pos hpos
  let A : Set E := L ⁻¹' Metric.closedBall c ε
  have hCl : IsClosed A := Metric.isClosed_closedBall.preimage L.continuous
  have hCv : Convex ℝ A := (convex_closedBall c ε).affine_preimage L.toLinearMap.toAffineMap
  have hEv : ∀ᶠ n in atTop, p n ∈ A := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hc ε hε
    exact eventually_atTop.mpr ⟨N,fun n hn => Metric.mem_closedBall.mpr (hN n hn).le⟩
  have hLE : dist (L x) c ≤ ε := Metric.mem_closedBall.mp (hx A hCl hCv hEv)
  exact (not_le_of_gt (half_lt_self hpos)) hLE

end TuranConvex
