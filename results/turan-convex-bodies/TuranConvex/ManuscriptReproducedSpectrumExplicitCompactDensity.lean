module
public import TuranConvex.ManuscriptScalarL1ConvolutionAndFourier
import TuranConvex.ManuscriptBoasKacRealLinePositivePhaseContinuity
import TuranConvex.ManuscriptBoasKacLineReflectionHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_reproduced_spectrum_explicit_compact_density
    (F χ k : ℝ → ℂ) (B : ℂ) (q : ℝ)
    (hF : Integrable F) (hχ : Integrable χ) (hχS : Function.support χ ⊆ Icc (-q) q)
    (hk : ∀ t : ℝ, k t = B * manuscript_scalar_negative_fourier χ t)
    (hRep : ∀ t : ℝ, (∫ y : ℝ, F (t-y) * k y) = F t) :
    let r := fun s => B * (χ s * (∫ x : ℝ, F x * Complex.exp ((x*s : ℝ) * Complex.I)))
    Integrable r ∧ Function.support r ⊆ Icc (-q) q ∧
      (∫ s : ℝ, ‖r s‖) ≤ ‖B‖ * (∫ x : ℝ, ‖F x‖) * (∫ s : ℝ, ‖χ s‖) ∧
      ∀ t, F t = manuscript_scalar_negative_fourier r t := by
  intro r
  let P (s x : ℝ) := Complex.exp ((x*s : ℝ) * Complex.I)
  let G (s : ℝ) := ∫ x : ℝ, F x * P s x
  let M := ∫ x : ℝ, ‖F x‖
  have hG : Continuous G := manuscript_actual_real_line_positive_phase_continuous F hF
  have hM (s : ℝ) : ‖G s‖ ≤ M := by
    refine norm_integral_le_of_norm_le hF.norm (ae_of_all _ fun x => ?_)
    change ‖F x * P s x‖ ≤ ‖F x‖
    rw [Complex.norm_mul, show ‖P s x‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  have hR (s : ℝ) : ‖r s‖ ≤ (‖B‖*M) * ‖χ s‖ := by
    change ‖B * (χ s*G s)‖ ≤ _
    rw [Complex.norm_mul, Complex.norm_mul]
    calc
      ‖B‖ * (‖χ s‖ * ‖G s‖) ≤ ‖B‖ * (‖χ s‖ * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM s) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖B‖*M) * ‖χ s‖ := by ring
  have hMaj : Integrable (fun s : ℝ => (‖B‖*M) * ‖χ s‖) := hχ.norm.const_mul _
  have hr : Integrable r := hMaj.mono'
    ((hχ.aestronglyMeasurable.mul hG.aestronglyMeasurable).const_mul _) (ae_of_all _ hR)
  refine ⟨hr,?_,?_,?_⟩
  · intro s hs
    by_contra hn
    have hz : χ s = 0 := by
      by_contra hh
      exact hn (hχS hh)
    exact (Function.mem_support.mp hs) (by change B*(χ s*G s)=0; rw [hz,zero_mul,mul_zero])
  · have H := integral_mono_ae hr.norm hMaj (ae_of_all _ hR)
    rwa [integral_const_mul] at H
  · intro t
    let E (s : ℝ) := Complex.exp ((-(s*t) : ℝ) * Complex.I)
    let A : ℝ ≃ᵐ ℝ := MeasurableEquiv.subLeft t
    have hA : MeasurePreserving A (volume : Measure ℝ) volume := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) t).comp
        manuscript_boas_kac_line_reflection_haar
      have heq : (fun x : ℝ => t + x) ∘ (fun x : ℝ => -x) = (A : ℝ → ℝ) := by
        funext x
        change t + -x = t-x
        rw [sub_eq_add_neg]
      rw [heq] at h
      exact h
    have hTrans : (∫ y : ℝ, F (t-y) * k y) = ∫ x : ℝ, F x * k (t-x) := by
      have H := hA.integral_comp' (fun x => F x * k (t-x))
      change (∫ y : ℝ, F (t-y) * k (t-(t-y))) = _ at H
      have hh (y : ℝ) : t-(t-y) = y := by ring
      simp_rw [hh] at H
      exact H
    let J (x s : ℝ) := (F x * χ s) * (E s * P s x)
    have hCont : Continuous (fun p : ℝ × ℝ => E p.2 * P p.2 p.1) := by
      unfold E P
      fun_prop
    have hJ : Integrable (Function.uncurry J) ((volume : Measure ℝ).prod volume) := by
      refine (hF.norm.mul_prod hχ.norm).mono'
        ((hF.mul_prod hχ).aestronglyMeasurable.mul hCont.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      change ‖(F p.1*χ p.2) * (E p.2 * P p.2 p.1)‖ ≤ ‖F p.1‖ * ‖χ p.2‖
      rw [Complex.norm_mul, Complex.norm_mul,
        Complex.norm_mul (E p.2), show ‖E p.2‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        show ‖P p.2 p.1‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one,mul_one]
    have hFirst (x : ℝ) : F x * k (t-x) = B * ∫ s : ℝ, J x s := by
      rw [hk, ← integral_const_mul]
      change F x * (B * ∫ s : ℝ, χ s * Complex.exp ((-(s*(t-x)) : ℝ) * Complex.I)) = _
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have hPhase : Complex.exp ((-(s*(t-x)) : ℝ) * Complex.I) = E s * P s x := by
        unfold E P
        rw [← Complex.exp_add]
        congr 1
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
        ring
      change (F x * B) * (χ s * _) = B * ((F x * χ s) * (E s * P s x))
      rw [hPhase]
      ring
    have hSecond (s : ℝ) : B * (∫ x : ℝ, J x s) = r s * E s := by
      have h : (∫ x : ℝ, J x s) = χ s * E s * G s := by
        change (∫ x : ℝ, J x s) = (χ s * E s) * (∫ x : ℝ, F x * P s x)
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (F x * χ s) * (E s * P s x) = (χ s * E s) * (F x * P s x)
        ring
      rw [h]
      change B * (χ s * E s * G s) = B * (χ s * G s) * E s
      ring
    calc
      F t = (∫ y : ℝ, F (t-y) * k y) := (hRep t).symm
      _ = (∫ x : ℝ, F x * k (t-x)) := hTrans
      _ = (∫ x : ℝ, B * (∫ s : ℝ, J x s)) := integral_congr_ae (ae_of_all _ hFirst)
      _ = (∫ s : ℝ, B * (∫ x : ℝ, J x s)) := by
        rw [integral_const_mul, integral_const_mul, integral_integral_swap hJ]
      _ = manuscript_scalar_negative_fourier r t := integral_congr_ae (ae_of_all _ hSecond)

end TuranConvex
