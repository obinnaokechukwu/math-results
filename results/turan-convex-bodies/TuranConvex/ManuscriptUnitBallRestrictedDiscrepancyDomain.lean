module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_unit_ball_restricted_discrepancy_domain
    {n : ℕ} (D : EuclideanSpace ℝ (Fin (n+1)) → ℂ)
    (hS : tsupport D ⊆ closedBall 0 1) (hD₂ : MemLp D 2 volume) :
    let E := EuclideanSpace ℝ (Fin (n+1))
    let μ : Measure E := volume
    let S := closedBall (0 : E) 1
    let m := μ.restrict S
    IsFiniteMeasure m ∧ MemLp D 2 m ∧
      m.real univ = μ.real S ∧
      (∫ x, ‖D x‖ ∂m) = (∫ x, ‖D x‖ ∂μ) ∧
      (∫ x, ‖D x‖^2 ∂m) = (∫ x, ‖D x‖^2 ∂μ) := by
  intro E μ S m
  have hZero (x : E) (hx : x ∉ S) : D x = 0 := by
    by_contra hDx
    exact hx (hS (subset_tsupport D hDx))
  have hFin : IsFiniteMeasure m :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  refine ⟨hFin,hD₂.restrict S,?_,?_,?_⟩
  · change (μ.restrict S univ).toReal = (μ S).toReal
    rw [Measure.restrict_apply_univ]
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hZero x hx,norm_zero])
  · exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hZero x hx,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)])

end TuranConvex
