module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory
open scoped ENNReal NNReal

namespace TuranLiteralPoisson

public theorem lp_two_literal_product_integral_continuous
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : MemLp g 2 μ) :
    Continuous (fun u : Lp ℂ 2 μ => ∫ x, u x * g x ∂μ) := by
  let J := fun u : Lp ℂ 2 μ => ∫ x, u x * g x ∂μ
  let K : ℝ≥0 := (ENNReal.toReal (eLpNorm g 2 μ)).toNNReal
  let _ : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  have hmem (u : Lp ℂ 2 μ) :
      MemLp (fun x => u x * g x) 1 μ := (Lp.memLp u).fun_mul hg
  have hI (u : Lp ℂ 2 μ) : Integrable (fun x => u x * g x) μ :=
    memLp_one_iff_integrable.mp (hmem u)
  have hBound (u : Lp ℂ 2 μ) : ‖J u‖ ≤ ‖u‖ * (K : ℝ) := by
    have hh : eLpNorm (fun x => u x * g x) 1 μ ≤ eLpNorm u 2 μ * eLpNorm g 2 μ := by
      exact eLpNorm_smul_le_mul_eLpNorm (r := 1) (Lp.aestronglyMeasurable u) hg.aestronglyMeasurable
    have htop : eLpNorm u 2 μ * eLpNorm g 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) hg.eLpNorm_ne_top
    calc
      ‖J u‖ ≤ ∫ x, ‖u x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (eLpNorm (fun x => u x * g x) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hI u).aestronglyMeasurable,
          integral_norm_eq_lintegral_eNorm (hI u).aestronglyMeasurable]
      _ ≤ (eLpNorm u 2 μ * eLpNorm g 2 μ).toReal := ENNReal.toReal_mono htop hh
      _ = ‖u‖ * (K : ℝ) := by
        rw [ENNReal.toReal_mul, Lp.norm_def]
        simp only [K, Real.coe_toNNReal', max_eq_left ENNReal.toReal_nonneg]
  have hsub (u v : Lp ℂ 2 μ) : J u - J v = J (u - v) := by
    dsimp only [J]
    rw [← integral_sub (hI u) (hI v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    change u x * g x - v x * g x = (u - v) x * g x
    change (u - v) x = u x - v x at hx
    rw [hx, sub_mul]
  change Continuous J
  refine ((lipschitzWith_iff_dist_le_mul (K := K)).2 ?_).continuous
  intro u v
  rw [dist_eq_norm, dist_eq_norm, hsub u v]
  exact (hBound (u - v)).trans_eq (mul_comm _ _)
end TuranLiteralPoisson
