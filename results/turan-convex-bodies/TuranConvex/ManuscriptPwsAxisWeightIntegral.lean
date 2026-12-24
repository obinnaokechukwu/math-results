module
public import Turan.Standalone.PoissonCauchyMass
public import TuranConvex.CompareShapeVariationFinCoordinateProductIntegral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

@[expose] public noncomputable def manuscript_pws_axis_weight (x : ℝ) : ℝ :=
  ((1 + |x|)^3)⁻¹

public theorem manuscript_pws_axis_weight_pos (x : ℝ) :
    0 < manuscript_pws_axis_weight x := by
  unfold manuscript_pws_axis_weight
  positivity

public theorem manuscript_pws_axis_weight_integrable :
    Integrable manuscript_pws_axis_weight := by
  have hc : Integrable (fun x : ℝ => 1 / (1 + x^2)) := by
    refine (TuranLiteralPoisson.cauchy_unit_mass.1.mul_const Real.pi).congr ?_
    exact ae_of_all _ fun x => div_mul_cancel₀ _ Real.pi_ne_zero
  apply hc.mono' (by
    unfold manuscript_pws_axis_weight
    have h : Continuous (fun x : ℝ => (1 + |x|)^3) :=
      (continuous_const.add continuous_abs).pow 3
    exact (h.inv₀ (fun x => by positivity)).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  change ‖manuscript_pws_axis_weight x‖ ≤ 1 / (1 + x^2)
  rw [Real.norm_of_nonneg (manuscript_pws_axis_weight_pos x).le,
    manuscript_pws_axis_weight, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hx : |x|^2 = x^2 := sq_abs x
  have hh : 0 ≤ |x|^3 := by positivity
  nlinarith [abs_nonneg x]

public theorem manuscript_pws_axis_weight_product_integrable {d : ℕ} :
    Integrable (fun x : Fin d → ℝ => ∏ j, manuscript_pws_axis_weight (x j)) := by
  change Integrable (fun x : Fin d → ℝ => ∏ j, manuscript_pws_axis_weight (x j))
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
  exact Integrable.compareShapeVariation_fin_nat_prod
    (fun _ : Fin d => manuscript_pws_axis_weight_integrable)

end TuranConvex
