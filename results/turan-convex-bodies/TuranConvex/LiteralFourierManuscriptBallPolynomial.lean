module
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Norm

open MeasureTheory Set Metric

namespace TuranConvex

@[expose] public noncomputable def manuscriptBallPolynomial
    {d r : ℕ} (q : Fin (r+1) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin (r+1), q j * ‖x‖^(2*j.val)

@[expose] public noncomputable def manuscriptBallPolynomialDensity
    (d r : ℕ) (q : Fin (r+1) → ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  (closedBall 0 1).indicator (fun x => Complex.ofReal (manuscriptBallPolynomial q x))

public theorem manuscriptBallPolynomialDensity_memLp
    (d r : ℕ) (q : Fin (r+1) → ℝ) (p : ENNReal) :
    MemLp (manuscriptBallPolynomialDensity d r q) p volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := closedBall (0 : E) 1
  let G (x : E) := Complex.ofReal (manuscriptBallPolynomial q x)
  let P := manuscriptBallPolynomialDensity d r q
  have hB : IsCompact B := isCompact_closedBall _ _
  have hc : Continuous G := by
    apply Complex.continuous_ofReal.comp
    unfold manuscriptBallPolynomial
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_norm.pow _)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hc.continuousOn
  have hs : tsupport P ⊆ B := by
    apply closure_minimal _ hB.isClosed
    intro x hx
    by_contra h
    exact (Function.mem_support.mp hx) (indicator_of_notMem h G)
  have hcs : HasCompactSupport P := hB.of_isClosed_subset isClosed_closure hs
  have hm : AEStronglyMeasurable P volume := hc.aestronglyMeasurable.indicator hB.measurableSet
  refine hcs.memLp_of_bound hm (max M 0) (ae_of_all _ fun x => ?_)
  change ‖B.indicator G x‖ ≤ max M 0
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact (hM x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, norm_zero]
    exact le_max_right _ _

end TuranConvex
