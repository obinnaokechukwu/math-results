module
public import TuranConvex.ManuscriptPwsAxisWeightIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_pws_axis_sides_vanish
    (F : ℂ → ℂ) {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hb : ∀ x y : ℝ, 0 ≤ y →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C * (1+y) * Real.exp (-δ*y)) * manuscript_pws_axis_weight x) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ (n : ℕ) (y : ℝ), y ∈ uIoc 0 t →
        ‖F ((n : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B n ∧
        ‖F (-(n : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B n := by
  let B (n : ℕ) := (C * (1+t)) * manuscript_pws_axis_weight n
  have hW : Tendsto (fun n : ℕ => manuscript_pws_axis_weight n) atTop (𝓝 0) := by
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
    have hEq : (fun n : ℕ => manuscript_pws_axis_weight n) =
        (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 3) := by
      funext n
      rw [manuscript_pws_axis_weight, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
      rw [add_comm 1 (n : ℝ), one_div, inv_pow]
    rw [hEq]
    simpa only [zero_pow (by decide : 3 ≠ 0)] using H
  refine ⟨B, ?_, ?_⟩
  · simpa only [B, mul_zero] using hW.const_mul (C*(1+t))
  · intro n y hy
    rw [uIoc_of_le ht] at hy
    have hy0 : 0 ≤ y := hy.1.le
    have hE : Real.exp (-δ*y) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hL : C * (1+y) * Real.exp (-δ*y) ≤ C * (1+t) := by
      calc
        _ ≤ C * (1+y) * 1 := mul_le_mul_of_nonneg_left hE (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (add_le_add_right hy.2 1) hC
    have hpos (x : ℝ) : 0 ≤ manuscript_pws_axis_weight x :=
      (manuscript_pws_axis_weight_pos x).le
    have hposSide := (hb (n : ℝ) y hy0).trans
      (mul_le_mul_of_nonneg_right hL (hpos (n : ℝ)))
    have hnegSide := (hb (-(n : ℝ)) y hy0).trans
      (mul_le_mul_of_nonneg_right hL (hpos (-(n : ℝ))))
    exact ⟨by simpa only [B, Complex.ofReal_natCast] using hposSide,
      by simpa only [B, Complex.ofReal_neg, Complex.ofReal_natCast,
        manuscript_pws_axis_weight, abs_neg] using hnegSide⟩

end TuranConvex
