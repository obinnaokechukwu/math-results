module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_scalar_weighted_tail_reproduction_absorption
    (F : ℝ → ℂ) (d : ℕ) (B δ : ℝ) (hδ : 0 < δ)
    (hsmall : 2*δ*B ≤ 1/2) (hF : Integrable F)
    (hW : Integrable (fun x : ℝ => |x|^d * ‖F x‖))
    (hUniform : ∀ t : ℝ, ‖F t‖ ≤ B * (∫ x : ℝ, ‖F x‖)) :
    (∫ x : ℝ, ‖F x‖) ≤ (2 / δ^d) * (∫ x : ℝ, |x|^d * ‖F x‖) := by
  let M : ℝ := ∫ x : ℝ, ‖F x‖
  let W : ℝ := ∫ x : ℝ, |x|^d * ‖F x‖
  let S : Set ℝ := Icc (-δ) δ
  let L : ℝ := ∫ x in S, ‖F x‖
  let U : ℝ := ∫ x in Sᶜ, ‖F x‖
  have hs : MeasurableSet S := measurableSet_Icc
  have hP : 0 < δ^d := pow_pos hδ _
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hSplit : L + U = M := integral_add_compl hs hF.norm
  have hL : L ≤ (B*M) * (2*δ) := by
    have H : L ≤ (volume : Measure ℝ).real S * (B*M) := by
      have hVol : (volume : Measure ℝ) S < ⊤ := measure_Icc_lt_top
      have hI₁ : IntegrableOn (fun x : ℝ => ‖F x‖) S (volume : Measure ℝ) :=
        hF.norm.integrableOn
      have hI₂ : IntegrableOn (fun _ : ℝ => B*M) S (volume : Measure ℝ) :=
        integrableOn_const (μ := (volume : Measure ℝ)) (s := S) (C := B*M) hVol.ne
      have h := setIntegral_mono_on hI₁ hI₂ hs (fun x _ => hUniform x)
      have hC : (∫ _ : ℝ in S, B*M) = (volume : Measure ℝ).real S * (B*M) := by
        rw [setIntegral_const, smul_eq_mul]
      exact h.trans_eq hC
    have hvol : (volume : Measure ℝ).real S = 2*δ := by
      change (volume : Measure ℝ).real (Icc (-δ) δ) = 2*δ
      rw [Real.volume_real_Icc_of_le (by linarith : -δ ≤ δ)]
      ring
    rw [hvol,mul_comm (2*δ)] at H
    exact H
  have hFar : δ^d * U ≤ W := by
    have hfar (x : ℝ) (hx : x ∈ Sᶜ) : δ^d * ‖F x‖ ≤ |x|^d * ‖F x‖ := by
      have hδx : δ ≤ |x| := by
        by_contra hn
        have h : |x| < δ := lt_of_not_ge hn
        exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hδ.le hδx _) (norm_nonneg _)
    have H : (∫ x in Sᶜ, δ^d * ‖F x‖) ≤ (∫ x in Sᶜ, |x|^d * ‖F x‖) :=
      setIntegral_mono_on (hF.norm.const_mul (δ^d)).integrableOn hW.integrableOn hs.compl hfar
    rw [integral_const_mul] at H
    exact H.trans (setIntegral_le_integral hW (ae_of_all _ fun x =>
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)))
  have hHalf : L ≤ M/2 := by
    calc
      L ≤ (B*M)*(2*δ) := hL
      _ = (2*δ*B)*M := by ring
      _ ≤ (1/2)*M := mul_le_mul_of_nonneg_right hsmall hM
      _ = M/2 := by ring
  have hU : M/2 ≤ U := by linarith
  have H : δ^d * (M/2) ≤ W := (mul_le_mul_of_nonneg_left hU hP.le).trans hFar
  have hh : M ≤ (2*W)/(δ^d) := (le_div_iff₀ hP).mpr (by linarith)
  calc
    M ≤ (2*W)/(δ^d) := hh
    _ = (2/(δ^d))*W := by ring

end TuranConvex
