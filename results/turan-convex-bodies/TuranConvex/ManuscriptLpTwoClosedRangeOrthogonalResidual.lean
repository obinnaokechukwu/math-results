module
public import TuranConvex.ManuscriptLpTwoClosedRangeNearest
public import TuranConvex.ManuscriptLpTwoResidualOrthogonality

open MeasureTheory
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_Lp2_closed_isometry_range_orthogonal_residual
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ) (z : Lp ℂ 2 μ) :
    ∃ v ∈ T.toLinearMap.range, ∀ g ∈ T.toLinearMap.range,
      (∫ x, (z-v) x * conj (g x) ∂μ) = 0 := by
  obtain ⟨v, hv, hmin⟩ := manuscript_Lp2_closed_isometry_range_nearest T z
  refine ⟨v, hv, fun g hg =>
    manuscript_Lp2_minimal_residual_has_zero_pairing T.toLinearMap.range (z-v) ?_ g hg⟩
  intro u hu t
  have h := hmin (v + (t : ℂ) • u) (T.toLinearMap.range.add_mem hv
    (T.toLinearMap.range.smul_mem _ hu))
  simpa only [sub_add_eq_sub_sub] using h

end TuranConvex
