module
public import TuranConvex.ManuscriptScalarNegativeFourierConjReflection
import TuranConvex.ManuscriptBoasKacLineReflectionHaar
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_compact_even_real_factor_scalar_density
    (g : ℝ → ℂ) (hg : Integrable g) (hS : Function.support g ⊆ Icc (-1) 1) :
    let gE := fun x => (2 : ℂ)⁻¹ * (g x + g (-x))
    let a := fun x => ((gE x).re : ℂ)
    let c := manuscript_scalar_negative_fourier g
    Integrable a ∧ Function.support a ⊆ Icc (-1) 1 ∧
      ∀ t, manuscript_scalar_negative_fourier a t = (((c t+c (-t))/2 : ℂ).re : ℂ) := by
  intro gE a c
  let G := fun x => g (-x)
  let H := fun x => conj (gE (-x))
  have hG : Integrable G :=
    manuscript_boas_kac_line_reflection_haar.integrable_comp_of_integrable hg
  have hE : Integrable gE := (hg.add hG).const_mul _
  have hHN : Integrable (fun x => gE (-x)) :=
    manuscript_boas_kac_line_reflection_haar.integrable_comp_of_integrable hE
  have hH : Integrable H := by
    refine hHN.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hHN.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      change ‖conj (gE (-x))‖ ≤ ‖gE (-x)‖
      rw [Complex.norm_conj]
  have hEven (x : ℝ) : gE (-x) = gE x := by
    change (2 : ℂ)⁻¹ * (g (-x) + g (-(-x))) = (2 : ℂ)⁻¹ * (g x + g (-x))
    rw [neg_neg,add_comm (g (-x))]
  have ha (x : ℝ) : a x = (2 : ℂ)⁻¹ * (gE x + H x) := by
    change ((gE x).re : ℂ) = (2 : ℂ)⁻¹ * (gE x + conj (gE (-x)))
    rw [hEven, Complex.re_eq_add_conj, div_eq_mul_inv, mul_comm]
  have ha₁ : Integrable a := ((hE.add hH).const_mul ((2 : ℂ)⁻¹)).congr
    (ae_of_all _ fun x => (ha x).symm)
  have haS : Function.support a ⊆ Icc (-1) 1 := by
    intro x hx
    by_contra hn
    have h0 : g x = 0 := by
      by_contra h
      exact hn (hS h)
    have h1 : g (-x) = 0 := by
      by_contra h
      have h' := hS h
      exact hn ⟨by linarith only [h'.2], by linarith only [h'.1]⟩
    exact (Function.mem_support.mp hx) (by
      change (↑(((2 : ℂ)⁻¹ * (g x + g (-x))).re) : ℂ) = 0
      rw [h0,h1,add_zero,mul_zero,Complex.zero_re,Complex.ofReal_zero])
  refine ⟨ha₁,haS,?_⟩
  intro t
  let P (v x : ℝ) := Complex.exp ((-(x*v) : ℝ) * Complex.I)
  have hAvg (f j : ℝ → ℂ) (hf : Integrable f) (hj : Integrable j) :
      manuscript_scalar_negative_fourier (fun x => (2 : ℂ)⁻¹ * (f x+j x)) t =
        (2 : ℂ)⁻¹ * (manuscript_scalar_negative_fourier f t +
          manuscript_scalar_negative_fourier j t) := by
    have hPc : Continuous (P t) := by unfold P; fun_prop
    have hM (v : ℝ → ℂ) (hv : Integrable v) : Integrable (fun x => v x * P t x) := by
      refine hv.norm.mono' (hv.aestronglyMeasurable.mul hPc.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by
        change ‖v x * P t x‖ ≤ ‖v x‖
        rw [Complex.norm_mul,show ‖P t x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    change (∫ x : ℝ, (2 : ℂ)⁻¹ * (f x+j x) * P t x) =
      (2 : ℂ)⁻¹ * ((∫ x : ℝ, f x*P t x) + (∫ x : ℝ, j x*P t x))
    simp_rw [mul_assoc,add_mul]
    rw [integral_const_mul, integral_add (hM f hf) (hM j hj)]
  have hFlip : manuscript_scalar_negative_fourier G t = c (-t) := by
    have hP (x : ℝ) : P (-t) (-x) = P t x := by
      unfold P
      rw [neg_mul_neg]
    have h := manuscript_boas_kac_line_reflection_haar.integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x => g x * P (-t) x)
    change (∫ x : ℝ, g (-x) * P (-t) (-x)) =
      (∫ x : ℝ, g x * P (-t) x) at h
    simp_rw [hP] at h
    exact h
  have hEf : manuscript_scalar_negative_fourier gE t = (c t+c (-t))/2 := by
    have Z := hAvg g G hg hG
    change manuscript_scalar_negative_fourier gE t =
      (2 : ℂ)⁻¹ * (c t + manuscript_scalar_negative_fourier G t) at Z
    rw [hFlip, mul_comm, ← div_eq_mul_inv] at Z
    exact Z
  have hHf : manuscript_scalar_negative_fourier H t =
      conj (manuscript_scalar_negative_fourier gE t) :=
    manuscript_scalar_negative_fourier_conj_reflection gE t
  have haEq : a = (fun x => (2 : ℂ)⁻¹ * (gE x+H x)) := funext ha
  rw [haEq, hAvg gE H hE hH, hHf, hEf]
  simp only [Complex.re_eq_add_conj, div_eq_mul_inv]
  ring

end TuranConvex
