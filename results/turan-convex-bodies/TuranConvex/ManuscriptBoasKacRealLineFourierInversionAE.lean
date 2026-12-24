module
public import TuranConvex.ManuscriptBoasKacOneDimensionalFourierTransport
public import TuranConvex.ManuscriptBoasKacActualFourierInversionAE
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing

open MeasureTheory

namespace TuranConvex

public theorem manuscript_actual_real_line_literal_fourier_inversion_ae
    (f W : ℝ → ℂ) (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hW₁ : Integrable W) (hW₂ : MemLp W 2 volume)
    (hW : ∀ t : ℝ, W t = ∫ s : ℝ,
      f s * Complex.exp ((-(s*t) : ℝ) * Complex.I)) :
    f =ᵐ[volume] fun s : ℝ => (↑((2*Real.pi)⁻¹) : ℂ) *
      ∫ t : ℝ, W t * Complex.exp ((t*s : ℝ) * Complex.I) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let A := manuscript_one_dimensional_fourier_chart
  let p : E → ℂ := f ∘ A
  let C : ℂ := ↑((Real.sqrt ((2*Real.pi)^1))⁻¹)
  let K (s t : ℝ) : ℂ := Complex.exp ((t*s : ℝ) * Complex.I)
  let R (s : ℝ) : ℂ := (↑((2*Real.pi)⁻¹) : ℂ) * ∫ t : ℝ, W t * K s t
  have hA := manuscript_one_dimensional_fourier_chart_volume
  have hp₁ : Integrable p := hA.integrable_comp_of_integrable hf₁
  have hp₂ : MemLp p 2 volume := hf₂.comp_measurePreserving hA
  have hSpec : compareShapeVariation_manuscriptLiteralFourier p = W ∘ A := by
    funext x
    change (∫ y : E, Complex.exp ((-(inner ℝ y x) : ℝ) * Complex.I) * f (A y)) = W (A x)
    calc
      _ = ∫ y : E, f (A y) * Complex.exp ((-(inner ℝ y x) : ℝ) * Complex.I) :=
        integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
      _ = _ := (manuscript_one_dimensional_literal_fourier_integral_transport f
        (fun r => Complex.exp ((-r : ℝ) * Complex.I)) x).trans (hW (A x)).symm
  have hF₁ : Integrable (fun x => C * compareShapeVariation_manuscriptLiteralFourier p x) := by
    rw [hSpec]
    exact (hA.integrable_comp_of_integrable hW₁).const_mul C
  have hF₂ : MemLp (fun x => C * compareShapeVariation_manuscriptLiteralFourier p x) 2 volume := by
    rw [hSpec]
    exact (hW₂.comp_measurePreserving hA).const_mul C
  have hInv := manuscript_actual_normalized_literal_fourier_inversion_ae p hp₁ hp₂ hF₁ hF₂
  have hCC : C * C = (↑((2*Real.pi)⁻¹) : ℂ) := by
    change (↑((Real.sqrt ((2*Real.pi)^1))⁻¹) : ℂ) *
      (↑((Real.sqrt ((2*Real.pi)^1))⁻¹) : ℂ) = _
    rw [pow_one, ← Complex.ofReal_mul, ← pow_two, inv_pow,
      Real.sq_sqrt (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) Real.pi_pos.le)]
  have hI (x : E) :
      (∫ y : E, Complex.exp ((inner ℝ y x : ℝ) * Complex.I) *
        (C * compareShapeVariation_manuscriptLiteralFourier p y)) =
        C * ∫ t : ℝ, W t * K (A x) t := by
    rw [hSpec]
    calc
      _ = ∫ y : E, C * (W (A y) * Complex.exp ((inner ℝ y x : ℝ) * Complex.I)) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun y => by
          change Complex.exp ((inner ℝ y x : ℝ) * Complex.I) * (C * W (A y)) = _
          ac_rfl)
      _ = C * (∫ y : E, W (A y) * Complex.exp ((inner ℝ y x : ℝ) * Complex.I)) :=
        integral_const_mul _ _
      _ = _ := congrArg (fun z : ℂ => C*z)
        (manuscript_one_dimensional_literal_fourier_integral_transport W
          (fun r => Complex.exp ((r : ℝ) * Complex.I)) x)
  have hAE : (f ∘ A) =ᵐ[volume] (R ∘ A) := by
    filter_upwards [hInv] with x hx
    change p x = C * (∫ y : E, Complex.exp ((inner ℝ y x : ℝ) * Complex.I) *
      (C * compareShapeVariation_manuscriptLiteralFourier p y)) at hx
    rw [hI, ← mul_assoc, hCC] at hx
    exact hx
  have h := (MeasurePreserving.symm A hA).quasiMeasurePreserving.ae_eq_comp hAE
  filter_upwards [h] with s hs
  change f (A (A.symm s)) = R (A (A.symm s)) at hs
  rw [A.apply_symm_apply] at hs
  exact hs

end TuranConvex
