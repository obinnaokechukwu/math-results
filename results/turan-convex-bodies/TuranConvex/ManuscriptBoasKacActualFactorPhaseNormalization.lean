module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_boaskac_actual_factor_phase_normalization
    (W : ℝ → ℝ) (hW₀ : W 0 = 1)
    (g : ℝ → ℂ) (hSupp : Function.support g ⊆ Icc (-1) 1)
    (h₁ : Integrable g) (h₂ : MemLp g 2 volume)
    (hW : ∀ t : ℝ, ‖∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t) :
    ∃ b : ℝ → ℂ, Function.support b ⊆ Icc (-1) 1 ∧ Integrable b ∧ MemLp b 2 volume ∧
      (∫ s : ℝ, b s) = 1 ∧
      ∀ t : ℝ, ‖∫ s : ℝ, b s * Complex.exp ((-(s*t) : ℝ) * Complex.I)‖^2 = W t := by
  let u : ℂ := ∫ s : ℝ, g s
  let b (s : ℝ) : ℂ := conj u * g s
  have hu : ‖u‖^2 = 1 := by
    have H := hW 0
    rw [hW₀] at H
    simpa only [u,mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using H
  have hu' : conj u * u = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,Complex.ofReal_one]
  have hb₁ : Integrable b := h₁.const_mul _
  have hb₂ : MemLp b 2 volume := h₂.const_mul _
  refine ⟨b,?_,hb₁,hb₂,?_,?_⟩
  · intro s hs
    exact hSupp (fun h => hs (by unfold b; rw [h,mul_zero]))
  · unfold b
    rw [integral_const_mul]
    exact hu'
  · intro t
    have hF : (∫ s : ℝ, b s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) =
        conj u * ∫ s : ℝ, g s * Complex.exp ((-(s*t) : ℝ) * Complex.I) := by
      simp_rw [b,mul_assoc]
      exact integral_const_mul _ _
    rw [hF,norm_mul,mul_pow,Complex.norm_conj,hu,one_mul,hW]

end TuranConvex
