module
public import TuranConvex.ManuscriptPwsMultiplierDct
public import TuranConvex.ManuscriptLpTwoNormSquare

open MeasureTheory Filter
open scoped Topology

namespace TuranConvex

public theorem manuscript_inverse_isometry_multiplier_L2_limit
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (f : X → ℂ) (r : ℕ → X → ℂ)
    (hf : StronglyMeasurable f) (hf₂ : MemLp f 2 μ)
    (hr : ∀ n, StronglyMeasurable (r n)) (hb : ∀ n x, ‖r n x‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 1))
    (hfr : ∀ n, MemLp (fun x => r n x * f x) 2 μ) :
    Tendsto (fun n => ‖U.symm (hf₂.toLp f) -
      U.symm ((hfr n).toLp (fun x => r n x * f x))‖^2) atTop (𝓝 (0 : ℝ)) := by
  have hfi : Integrable (fun x => ‖f x‖^2) μ :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) hf₂ (by decide)
  refine (manuscript_bounded_multiplier_L2_error_integral f r hf hfi hr hb ht).congr ?_
  intro n
  let u := hf₂.toLp f
  let v := (hfr n).toLp (fun x => r n x * f x)
  change (∫ x, ‖r n x * f x - f x‖^2 ∂μ) = ‖U.symm u - U.symm v‖^2
  rw [← map_sub, U.symm.norm_map, manuscript_Lp2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v, hf₂.coeFn_toLp, (hfr n).coeFn_toLp] with x hs hu hv
  change (u - v) x = u x - v x at hs
  change u x = f x at hu
  change v x = r n x * f x at hv
  change ‖r n x * f x - f x‖^2 = ‖(u - v) x‖^2
  rw [hs, hu, hv, norm_sub_rev]

end TuranConvex
