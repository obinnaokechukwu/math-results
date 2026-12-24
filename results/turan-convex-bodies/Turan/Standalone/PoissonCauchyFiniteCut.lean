module
public import TuranConvex.CompareShapeVariationPoissonOneDimensionalFinite

open Filter MeasureTheory Set
open scoped Topology

namespace TuranLiteralPoisson

@[expose] public noncomputable def cauchyR (x : ℝ) : ℝ :=
  (1 / (1 + x ^ 2)) / Real.pi

@[expose] public def cauchyCut (n : ℕ) : Set ℝ :=
  Ioc (-(n : ℝ)) (n : ℝ)

public theorem cauchy_symmetric_cutoff_facts :
    Continuous cauchyR ∧
      (∀ n, IntegrableOn cauchyR (cauchyCut n)) ∧
      (∀ n, (∫ x in cauchyCut n, ‖cauchyR x‖) ≤ 1) ∧
      Tendsto (fun n => ∫ x in cauchyCut n, cauchyR x) atTop (𝓝 1) := by
  have hden (x : ℝ) : 0 < 1 + x ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
  have hfc : Continuous cauchyR :=
    (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun x => (hden x).ne')).div_const _
  have hfpos (x : ℝ) : 0 ≤ cauchyR x :=
    div_nonneg (div_nonneg zero_le_one (hden x).le) Real.pi_pos.le
  have hab (n : ℕ) : -(n : ℝ) ≤ (n : ℝ) :=
    (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  have hfi (n : ℕ) : IntegrableOn cauchyR (cauchyCut n) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mp (hfc.intervalIntegrable _ _)
  have heq (n : ℕ) : (∫ x in cauchyCut n, cauchyR x) =
      (Real.arctan (n : ℝ) + Real.arctan (n : ℝ)) / Real.pi := by
    rw [cauchyCut, ← intervalIntegral.integral_of_le (hab n)]
    simpa only [cauchyR, one_pow, div_one, Real.arctan_neg, sub_neg_eq_add] using
      (TuranConvex.compareShapeVariation_oneDimensionalCauchyMass_finite 1 (n : ℝ))
  have hB (n : ℕ) : (∫ x in cauchyCut n, ‖cauchyR x‖) ≤ 1 := by
    simp_rw [Real.norm_of_nonneg (hfpos _)]
    rw [heq, div_le_iff₀ Real.pi_pos, one_mul]
    exact (add_le_add (Real.arctan_lt_pi_div_two (n : ℝ)).le
      (Real.arctan_lt_pi_div_two (n : ℝ)).le).trans_eq (add_halves Real.pi)
  have harc : Tendsto (fun n : ℕ => Real.arctan (n : ℝ)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_natCast_atTop_atTop
  refine ⟨hfc, hfi, hB, ?_⟩
  simp_rw [heq]
  have hl := (harc.add harc).div_const Real.pi
  rwa [add_halves, div_self Real.pi_pos.ne'] at hl
end TuranLiteralPoisson
