module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Metric

namespace TuranConvex

public theorem manuscript_ballPolynomial_spectral_domain
    (d r : ℕ) (q : Fin (r+1) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let Q := manuscriptBallPolynomialDensity d r q
    b ≠ 0 ∧ Integrable Q ∧ MemLp Q 2 μ := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let B := closedBall (0 : E) 1
  change μ.real B ≠ 0 ∧ Integrable (manuscriptBallPolynomialDensity d r q) ∧
    MemLp (manuscriptBallPolynomialDensity d r q) 2 μ
  have hpos : 0 < μ B := measure_closedBall_pos μ (0 : E) zero_lt_one
  have hfin : μ B < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  exact ⟨(ENNReal.toReal_pos hpos.ne' hfin.ne).ne',
    memLp_one_iff_integrable.mp (manuscriptBallPolynomialDensity_memLp d r q 1),
    manuscriptBallPolynomialDensity_memLp d r q 2⟩

end TuranConvex
