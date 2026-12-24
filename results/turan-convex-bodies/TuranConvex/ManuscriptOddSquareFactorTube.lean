module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.Compact

open Metric Set

namespace TuranConvex

/-- The odd quotient remains controlled globally, including zero.
When applied to the actual density, f(w)=w*D(w²) comes from the
literal odd parity theorem; no division occurs inside the unit disk. -/
public theorem manuscript_odd_square_factor_tube
    (f D : ℂ → ℂ) (A : ℝ) (hD : Continuous D)
    (hFactor : ∀ w, f w = w * D (w^2))
    (hBound : ∀ w, ‖f w‖ ≤ A * Real.exp |w.im|) :
    ∃ C ≥ (0:ℝ), ∀ w, ‖D (w^2)‖ ≤ C * Real.exp |w.im| := by
  have hc : Continuous (fun w : ℂ => ‖D (w^2)‖) :=
    (hD.comp (continuous_id.pow 2)).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image hc.continuousOn
  let C := max A (max M 0)
  have hC : 0 ≤ C := (le_max_right M 0).trans (le_max_right A _)
  have hAC : A ≤ C := le_max_left _ _
  have hMC : M ≤ C := (le_max_left M 0).trans (le_max_right A _)
  refine ⟨C,hC,?_⟩
  intro w
  by_cases hw : ‖w‖ ≤ 1
  · have hwB : w ∈ closedBall (0:ℂ) 1 := by
      simpa [mem_closedBall,dist_eq_norm] using hw
    have hSmall : ‖D (w^2)‖ ≤ M := hM ⟨w,hwB,rfl⟩
    have hexp : 1 ≤ Real.exp |w.im| := Real.one_le_exp (abs_nonneg _)
    exact hSmall.trans (hMC.trans (le_mul_of_one_le_right hC hexp))
  · have hBig : ‖D (w^2)‖ ≤ ‖f w‖ := by
      rw [hFactor w,norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_of_lt (lt_of_not_ge hw))
    exact hBig.trans ((hBound w).trans
      (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le))

end TuranConvex
