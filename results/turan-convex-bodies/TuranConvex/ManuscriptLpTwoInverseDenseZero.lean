module
public import TuranConvex.ManuscriptLpTwoDenseDomain
public import TuranConvex.ManuscriptLpTwoResidualQuadratic
public import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_Lp2_zero_of_integrable_real_pair_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (r : Lp ℂ 2 μ)
    (h : ∀ g : Lp ℂ 2 μ, Integrable g μ →
      (∫ x, r x * conj (g x) ∂μ).re = 0) :
    r = 0 := by
  let S : Set (Lp ℂ 2 μ) := {g | ‖r-g‖^2 = ‖r‖^2 + ‖g‖^2}
  have hS : IsClosed S := isClosed_eq
    ((continuous_const.sub continuous_id).norm.pow 2)
    (continuous_const.add (continuous_id.norm.pow 2))
  have hD : (↑(manuscript_Lp2_integrable_submodule μ) : Set (Lp ℂ 2 μ)) ⊆ S := by
    intro g hg
    have hi := (manuscript_Lp2_mem_integrable_submodule_iff μ g).mp hg
    have H := manuscript_complex_Lp2_norm_sq_sub_real_smul r g 1
    rw [h g hi] at H
    change ‖r-g‖^2 = ‖r‖^2 + ‖g‖^2
    simpa using H
  have hr : r ∈ S := closure_minimal hD hS
    (manuscript_Lp2_integrable_submodule_dense_by_threshold μ r)
  change ‖r-r‖^2 = ‖r‖^2 + ‖r‖^2 at hr
  have hz : ‖r‖^2 = 0 := by
    rw [sub_self, norm_zero] at hr
    linarith
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hz))

end TuranConvex
