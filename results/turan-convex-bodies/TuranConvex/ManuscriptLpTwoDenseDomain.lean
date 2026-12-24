module
public import TuranConvex.ManuscriptLpTwoIntegrableSubmodule
public import TuranConvex.ManuscriptLpTwoNormSquare
public import TuranConvex.ManuscriptLpTwoThresholdDomain
public import TuranConvex.ManuscriptLpTwoThresholdDCT
public import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_Lp2_integrable_submodule_dense_by_threshold
    {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Dense ((manuscript_Lp2_integrable_submodule μ : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := by
  intro u
  let f := (Lp.aestronglyMeasurable u).mk u
  have hf : StronglyMeasurable f := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hfu : (fun x => u x) =ᵐ[μ] f := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hfp : MemLp f 2 μ := (Lp.memLp u).ae_eq hfu
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := Nat.one_div_pos_of_nat
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V (n : ℕ) := {x | e n ≤ ‖f x‖}.indicator f
  have hV (n : ℕ) : Integrable (V n) μ ∧ MemLp (V n) 2 μ :=
    manuscript_Lp2_threshold_indicator_domain f hf hfp (e n) (he n)
  let v (n : ℕ) := (hV n).2.toLp (V n)
  have hv (n : ℕ) : v n =ᵐ[μ] V n := (hV n).2.coeFn_toLp
  have hmem (n : ℕ) : v n ∈ manuscript_Lp2_integrable_submodule μ :=
    (manuscript_Lp2_mem_integrable_submodule_iff μ (v n)).mpr
      ((hV n).1.congr (hv n).symm)
  have hsq (n : ℕ) : ‖u - v n‖^2 = ∫ x, ‖f x - V n x‖^2 ∂μ := by
    rw [manuscript_Lp2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u (v n), hfu, hv n] with x hs hfx hvx
    change (u-v n) x = u x-v n x at hs
    change ‖(u-v n) x‖^2 = ‖f x-V n x‖^2
    rw [hs, hfx, hvx]
  have hlim := manuscript_Lp2_threshold_error_integral_tendsto_zero
    f hf (MemLp.integrable_norm_pow (p := (2 : ℕ)) hfp (by decide)) e he₀
  have hsqLim : Tendsto (fun n => ‖u-v n‖^2) atTop (𝓝 0) :=
    hlim.congr' (Eventually.of_forall fun n => (hsq n).symm)
  have hn : Tendsto (fun n => ‖v n-u‖) atTop (𝓝 0) := by
    have H := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsqLim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, norm_sub_rev] using H
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hn)
    (Eventually.of_forall hmem)

end TuranConvex
