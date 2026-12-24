module
public import Turan.Standalone.PoissonCutoff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped Topology

namespace TuranLiteralPoisson

public theorem exp_complex_integrable_and_integral_Ioi_zero {c : ℂ} (hc : c.re < 0) :
    IntegrableOn (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Complex.exp (c * (x : ℂ))) = -1 / c := by
  let f : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let s : ℕ → Set ℝ := fun n => Iic (n : ℝ)
  have hfc : Continuous f := by unfold f; fun_prop
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_Iic
  have hmono : Monotone s := by
    intro n m hnm x hx
    exact (show x ≤ (n : ℝ) from hx).trans (Nat.cast_le.mpr hnm)
  have hcover (x : ℝ) : ∃ n, x ∈ s n := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn.le⟩
  have hrestrict (n : ℕ) : μ.restrict (s n) =
      volume.restrict (Ioc (0 : ℝ) (n : ℝ)) := by
    rw [show μ = volume.restrict (Ioi (0 : ℝ)) from rfl,
      Measure.restrict_restrict (hs n)]
    congr 1
    ext x
    change (x ≤ (n : ℝ) ∧ 0 < x) ↔ (0 < x ∧ x ≤ (n : ℝ))
    exact and_comm
  have hfi (n : ℕ) : IntegrableOn f (s n) μ := by
    change Integrable f (μ.restrict (s n))
    rw [hrestrict]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
      (hfc.intervalIntegrable _ _)
  have hnorm (x : ℝ) : ‖f x‖ = Real.exp (c.re * x) := by
    simp [f, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  have hB (n : ℕ) : (∫ x in s n, ‖f x‖ ∂μ) ≤ -(c.re)⁻¹ := by
    rw [hrestrict, ← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    simp_rw [hnorm]
    rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hc.ne, mul_zero, integral_exp,
      Real.exp_zero, smul_eq_mul]
    have hk : c.re⁻¹ ≤ 0 := inv_nonpos.mpr hc.le
    have hprod := mul_nonpos_of_nonpos_of_nonneg hk
      (Real.exp_pos (c.re * (n : ℝ))).le
    rw [mul_sub, mul_one]
    simpa only [zero_sub] using sub_le_sub_right hprod c.re⁻¹
  obtain ⟨hInt, hLim⟩ := integrable_and_integral_tendsto_of_cutoff
    hfc.stronglyMeasurable hs hmono hcover hfi hB
  have heq (n : ℕ) : (∫ x in s n, f x ∂μ) =
      (Complex.exp (c * ((n : ℝ) : ℂ)) - 1) / c := by
    rw [hrestrict, ← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    unfold f
    rw [integral_exp_mul_complex hc0]
    simp
  have hw : Tendsto (fun x : ℝ => Complex.exp (c * (x : ℂ))) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using
      tendsto_const_nhds.neg_mul_atTop hc tendsto_id
  have hl' : Tendsto (fun n => ∫ x in s n, f x ∂μ) atTop (𝓝 (-1 / c)) := by
    simp_rw [heq]
    simpa using ((hw.comp tendsto_natCast_atTop_atTop).sub_const 1).div_const c
  exact ⟨hInt, tendsto_nhds_unique hLim hl'⟩
end TuranLiteralPoisson
