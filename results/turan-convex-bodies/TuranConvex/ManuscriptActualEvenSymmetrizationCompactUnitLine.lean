module
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace TuranConvex

@[expose] public noncomputable def manuscript_negative_scalar_phase (s t : ℝ) : ℂ :=
  Complex.exp ((-(s*t) : ℝ) * Complex.I)

public theorem manuscript_actual_even_symmetrization_compact_unit_line
    (φ : ℝ → ℂ) (hφ : Integrable φ) (hS : Function.support φ ⊆ Icc (-1) 1)
    (F : ℝ → ℂ) (hF : Function.Even F)
    (hEq : ∀ t, F t = ∫ s : ℝ, φ s * manuscript_negative_scalar_phase s t) :
    let φE := fun s : ℝ => (2 : ℂ)⁻¹ * (φ s + φ (-s))
    Function.Even φE ∧ Integrable φE ∧ Function.support φE ⊆ Icc (-1) 1 ∧
      ∀ t, F t = ∫ s : ℝ, φE s * manuscript_negative_scalar_phase s t := by
  let N : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hNR : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) volume :=
    N.measurePreserving
  have hNeg : Integrable (fun s : ℝ => φ (-s)) := hNR.integrable_comp_of_integrable hφ
  let φE := fun s : ℝ => (2 : ℂ)⁻¹ * (φ s + φ (-s))
  refine ⟨?_, (hφ.add hNeg).const_mul _, ?_, ?_⟩
  · intro s
    change (2 : ℂ)⁻¹ * (φ (-s) + φ (- -s)) = (2 : ℂ)⁻¹ * (φ s + φ (-s))
    rw [neg_neg, add_comm (φ (-s))]
  · intro s hs
    by_contra hn
    have hn' : -s ∉ Icc (-1 : ℝ) 1 := by
      intro hN
      apply hn
      exact ⟨by linarith only [hN.2], by linarith only [hN.1]⟩
    have h0 : φ s = 0 := by
      by_contra H
      exact hn (hS H)
    have h1 : φ (-s) = 0 := by
      by_contra H
      exact hn' (hS H)
    exact (Function.mem_support.mp hs) (by rw [h0, h1, add_zero, mul_zero])
  · intro t
    let P := fun s : ℝ => manuscript_negative_scalar_phase s t
    have hPc : Continuous P := by
      unfold P manuscript_negative_scalar_phase
      fun_prop
    have hPn (s : ℝ) : ‖P s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h₁ : Integrable (fun s => φ s * P s) := by
      refine hφ.norm.mono' (hφ.aestronglyMeasurable.mul hPc.aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => by rw [norm_mul,hPn,mul_one]
    have h₂ : Integrable (fun s => φ (-s) * P s) := by
      refine hNeg.norm.mono' (hNeg.aestronglyMeasurable.mul hPc.aestronglyMeasurable) ?_
      exact ae_of_all _ fun s => by rw [norm_mul,hPn,mul_one]
    have hFlip : (∫ s : ℝ, φ (-s) * P s) = F t := by
      let G := fun s : ℝ => φ s * manuscript_negative_scalar_phase s (-t)
      calc
        _ = ∫ s : ℝ, G (-s) := by
          apply integral_congr_ae
          exact ae_of_all _ fun s => by
            change φ (-s) * manuscript_negative_scalar_phase s t =
              φ (-s) * manuscript_negative_scalar_phase (-s) (-t)
            change φ (-s) * Complex.exp ((-(s*t) : ℝ) * Complex.I) =
              φ (-s) * Complex.exp (((-((-s)*(-t))) : ℝ) * Complex.I)
            rw [neg_mul_neg]
        _ = ∫ s : ℝ, G s := N.measurePreserving.integral_comp' (f := N.toMeasurableEquiv) G
        _ = F (-t) := (hEq (-t)).symm
        _ = F t := hF t
    symm
    calc
      _ = ∫ s : ℝ, (2 : ℂ)⁻¹ * (φ s * P s + φ (-s) * P s) := by
        apply integral_congr_ae
        exact ae_of_all _ fun s => by
          change ((2 : ℂ)⁻¹ * (φ s + φ (-s))) * P s =
            (2 : ℂ)⁻¹ * (φ s * P s + φ (-s) * P s)
          rw [mul_assoc, add_mul]
      _ = F t := by
        rw [integral_const_mul, integral_add h₁ h₂, ← hEq t, hFlip]
        have h : (2 : ℂ)⁻¹ * (F t + F t) = F t := by
          rw [← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
        exact h

end TuranConvex
