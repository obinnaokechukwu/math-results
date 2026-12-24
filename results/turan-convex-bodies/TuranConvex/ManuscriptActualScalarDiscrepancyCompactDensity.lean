module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_actual_scalar_discrepancy_compact_density
    (f a ψ : ℝ → ℂ) (hf : Integrable f) (ha : Integrable a) (hψ : Integrable ψ)
    (hfS : Function.support f ⊆ Icc (-2) 2)
    (haS : Function.support a ⊆ Icc (-1) 1) (hψS : Function.support ψ ⊆ Icc (-1) 1) :
    let u := fun x => a x - ψ x
    let R := fun x => f x - manuscript_scalar_L1_convolution a a x +
      manuscript_scalar_L1_convolution u u x
    Integrable R ∧ Function.support R ⊆ Icc (-2) 2 ∧
      ∀ t, manuscript_scalar_negative_fourier R t =
        manuscript_scalar_negative_fourier f t - (manuscript_scalar_negative_fourier a t)^2 +
          (manuscript_scalar_negative_fourier a t - manuscript_scalar_negative_fourier ψ t)^2 := by
  intro u R
  let aa := manuscript_scalar_L1_convolution a a
  let uu := manuscript_scalar_L1_convolution u u
  have hu : Integrable u := ha.sub hψ
  have huS : Function.support u ⊆ Icc (-1) 1 := by
    intro x hx
    by_contra hn
    have H₁ : a x = 0 := by
      by_contra H
      exact hn (haS H)
    have H₂ : ψ x = 0 := by
      by_contra H
      exact hn (hψS H)
    exact (Function.mem_support.mp hx) (by change a x-ψ x = 0; rw [H₁,H₂,sub_zero])
  obtain ⟨haa,haaF⟩ := manuscript_scalar_L1_convolution_literal_fourier a a ha ha
  obtain ⟨huu,huuF⟩ := manuscript_scalar_L1_convolution_literal_fourier u u hu hu
  have haaS := manuscript_scalar_L1_convolution_compact_support a a 1 1 haS haS
  have huuS := manuscript_scalar_L1_convolution_compact_support u u 1 1 huS huS
  refine ⟨(hf.sub haa).add huu, ?_, ?_⟩
  · intro x hx
    by_contra hn
    have hN : x ∉ Icc (-(1+1) : ℝ) (1+1) := by
      simpa only [show (1+1:ℝ) = 2 from (two_mul (1:ℝ)).symm.trans (mul_one 2)] using hn
    have H₀ : f x = 0 := by
      by_contra H
      exact hn (hfS H)
    have H₁ : aa x = 0 := by
      by_contra H
      exact hN (haaS H)
    have H₂ : uu x = 0 := by
      by_contra H
      exact hN (huuS H)
    exact (Function.mem_support.mp hx) (by change f x-aa x+uu x=0; rw [H₀,H₁,H₂,sub_zero,add_zero])
  · intro t
    let P (x : ℝ) := Complex.exp ((-(x*t) : ℝ)*Complex.I)
    have hPc : Continuous P := by unfold P; fun_prop
    have hPn (x : ℝ) : ‖P x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hMult (D : ℝ → ℂ) (hD : Integrable D) : Integrable (fun x => D x*P x) := by
      refine hD.norm.mono' (hD.aestronglyMeasurable.mul hPc.aestronglyMeasurable) ?_
      exact ae_of_all _ fun x => by rw [norm_mul,hPn,mul_one]
    have hU : manuscript_scalar_negative_fourier u t =
        manuscript_scalar_negative_fourier a t - manuscript_scalar_negative_fourier ψ t := by
      change (∫ x : ℝ, (a x - ψ x)*P x) =
        (∫ x : ℝ, a x*P x) - (∫ x : ℝ, ψ x*P x)
      simp_rw [sub_mul]
      exact integral_sub (hMult a ha) (hMult ψ hψ)
    have hR : manuscript_scalar_negative_fourier R t =
        manuscript_scalar_negative_fourier f t - manuscript_scalar_negative_fourier aa t +
          manuscript_scalar_negative_fourier uu t := by
      change (∫ x : ℝ, (f x-aa x+uu x)*P x) =
        (∫ x : ℝ, f x*P x) - (∫ x : ℝ, aa x*P x) + (∫ x : ℝ, uu x*P x)
      simp_rw [add_mul,sub_mul]
      have hfa : Integrable (fun x => f x*P x - aa x*P x) := (hMult f hf).sub (hMult aa haa)
      rw [integral_add hfa (hMult uu huu), integral_sub (hMult f hf) (hMult aa haa)]
    have hAA : manuscript_scalar_negative_fourier aa t =
        manuscript_scalar_negative_fourier a t * manuscript_scalar_negative_fourier a t := haaF t
    have hUU : manuscript_scalar_negative_fourier uu t =
        manuscript_scalar_negative_fourier u t * manuscript_scalar_negative_fourier u t := huuF t
    rw [hR,hAA,hUU,hU]
    ring

end TuranConvex
