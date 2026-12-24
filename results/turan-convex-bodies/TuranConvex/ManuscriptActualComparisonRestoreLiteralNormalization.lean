module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
import TuranConvex.CompareShapeVariationLiteralAutocorrelationSquare
import TuranConvex.ManuscriptActualNormalizedIndicatorLiteralFourierSquareMass
import TuranConvex.ManuscriptActualNormalizedIndicatorEvenRealUnitMass
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_comparison_restore_literal_normalization
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hVol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (I : ℝ)
    (hI : (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K ≤ I) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let vol := μ.real K
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let F := compareShapeVariation_manuscriptLiteralFourier f
    let ι := K.indicator (fun _ : E => (1 : ℂ))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑(vol⁻¹) : ℂ)))
    let C := fun x : E => (vol⁻¹ : ℂ) * compareShapeVariation_literalAutocorrelation ι x
    let fOriginal := fun x : E => (I : ℂ)*f x
    let dK := κ * ∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier fOriginal ξ -
      compareShapeVariation_manuscriptLiteralFourier C ξ‖
    Integrable F μ → (∀ ξ, (F ξ).im = 0) →
    dK ≤ (I/b) * ((b*κ)* ∫ ξ : E, |(F ξ).re-((Θ ξ).re)^2|) + I/vol - 1 := by
  intro E μ vol b κ F ι Θ C fOriginal dK hF hFr
  have hb : 0 < b := ENNReal.toReal_pos
    (measure_closedBall_pos μ (0 : E) zero_lt_one).ne'
    ((isCompact_closedBall (0 : E) 1).measure_lt_top (μ := μ)).ne
  have hIp : 0 < I := hVol.trans_le hI
  have hκ : 0 ≤ κ := inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
  have hι : Integrable ι μ :=
    (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const (hK.measure_lt_top (μ := μ)).ne)
  have hScale (s : ℂ) (u : E → ℂ) (ξ : E) :
      compareShapeVariation_manuscriptLiteralFourier (fun x => s*u x) ξ =
        s * compareShapeVariation_manuscriptLiteralFourier u ξ := by
    let k := fun x : E => Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)
    change (∫ x : E, k x * (s*u x) ∂μ) = s * (∫ x : E, k x * u x ∂μ)
    calc
      _ = ∫ x : E, s * (k x*u x) ∂μ := integral_congr_ae
        (ae_of_all μ (fun x => mul_left_comm (k x) s (u x)))
      _ = _ := integral_const_mul s _
  have hΘScale (ξ : E) : Θ ξ = (vol⁻¹ : ℂ)*compareShapeVariation_manuscriptLiteralFourier ι ξ := by
    have H : K.indicator (fun _ : E => (↑(vol⁻¹) : ℂ)) = (fun x : E => (vol⁻¹ : ℂ)*ι x) := by
      funext x
      by_cases hx : x ∈ K
      · simp only [ι,indicator_of_mem hx,mul_one,Complex.ofReal_inv]
      · simp only [ι,indicator_of_notMem hx,mul_zero]
    change compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑(vol⁻¹) : ℂ))) ξ = _
    rw [H,hScale]
  obtain ⟨_,_,_,_,hΘR⟩ := manuscript_actual_normalized_indicator_volume_phase_and_symmetry K hK hSym hVol
  obtain ⟨hΘI,hΘM⟩ := manuscript_actual_normalized_indicator_literal_Fourier_square_mass K hK hVol
  have hThetaSq (ξ : E) : ‖Θ ξ‖^2 = ((Θ ξ).re)^2 := by
    have H : ((Θ ξ).re : ℂ) = Θ ξ := Complex.conj_eq_iff_re.mp (hΘR ξ)
    calc
      _ = ‖((Θ ξ).re : ℂ)‖^2 := congrArg (fun z : ℂ => ‖z‖^2) H.symm
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hΘII : Integrable (fun ξ : E => ((Θ ξ).re)^2) μ := hΘI.congr (ae_of_all μ hThetaSq)
  have hΘscaledMass : κ * ∫ ξ : E, ((Θ ξ).re)^2 ∂μ = vol⁻¹ := by
    have HI := integral_congr_ae (ae_of_all μ hThetaSq)
    rw [HI] at hΘM
    change (b*κ)*(∫ ξ : E, ((Θ ξ).re)^2 ∂μ) = b/vol at hΘM
    apply mul_left_cancel₀ hb.ne'
    rw [← mul_assoc,hΘM,div_eq_mul_inv]
  have hC (ξ : E) : compareShapeVariation_manuscriptLiteralFourier C ξ =
      (vol : ℂ)*((Θ ξ)^2) := by
    let W := compareShapeVariation_manuscriptLiteralFourier ι ξ
    have hW : W = (vol : ℂ)*Θ ξ := by
      rw [hΘScale ξ]
      change W = (vol : ℂ)*((vol⁻¹ : ℂ)*W)
      rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hVol.ne'),one_mul]
    change compareShapeVariation_manuscriptLiteralFourier
      (fun x : E => (vol⁻¹ : ℂ)*compareShapeVariation_literalAutocorrelation ι x) ξ = _
    rw [hScale,compareShapeVariation_literalFourierAutocorrelation_square ι hι]
    change (vol⁻¹ : ℂ)*(W*conj W) = _
    rw [hW,map_mul,Complex.conj_ofReal,hΘR]
    have hV : (vol⁻¹ : ℂ)*(vol : ℂ) = 1 := by
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hVol.ne')
    calc
      _ = ((vol⁻¹ : ℂ)*(vol : ℂ)) * ((vol : ℂ)*(Θ ξ)^2) := by ring
      _ = _ := by rw [hV,one_mul]
  have hPT (ξ : E) :
      ‖compareShapeVariation_manuscriptLiteralFourier fOriginal ξ -
        compareShapeVariation_manuscriptLiteralFourier C ξ‖ ≤
        I*|(F ξ).re-((Θ ξ).re)^2| + (I-vol)*((Θ ξ).re)^2 := by
    have hRF : ((F ξ).re : ℂ) = F ξ :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hFr ξ))
    have hRT : ((Θ ξ).re : ℂ) = Θ ξ := Complex.conj_eq_iff_re.mp (hΘR ξ)
    change ‖compareShapeVariation_manuscriptLiteralFourier (fun x : E => (I : ℂ)*f x) ξ -
      compareShapeVariation_manuscriptLiteralFourier C ξ‖ ≤ _
    rw [hScale,hC ξ]
    change ‖(I : ℂ)*F ξ-(vol : ℂ)*(Θ ξ)^2‖ ≤ _
    calc
      _ = |I*(F ξ).re-vol*((Θ ξ).re)^2| := by
        rw [show (I : ℂ)*F ξ-(vol : ℂ)*(Θ ξ)^2 =
          ((I*(F ξ).re-vol*((Θ ξ).re)^2 : ℝ) : ℂ) by
          simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,hRF,hRT]]
        rw [Complex.norm_real,Real.norm_eq_abs]
      _ = |I*((F ξ).re-((Θ ξ).re)^2)+(I-vol)*((Θ ξ).re)^2| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans_eq (by
        have hIvol : (0 : ℝ) ≤ I-vol := sub_nonneg.mpr hI
        simp only [abs_mul,abs_of_nonneg hIp.le,abs_of_nonneg hIvol,
          abs_of_nonneg (sq_nonneg ((Θ ξ).re))])
  have hFRe : Integrable (fun ξ : E => (F ξ).re) μ := hF.re
  have hGap : Integrable (fun ξ : E => |(F ξ).re-((Θ ξ).re)^2|) μ :=
    (hFRe.sub hΘII).abs
  have hA : Integrable (fun ξ : E => I*|(F ξ).re-((Θ ξ).re)^2|) μ := hGap.const_mul I
  have hB : Integrable (fun ξ : E => (I-vol)*((Θ ξ).re)^2) μ := hΘII.const_mul (I-vol)
  have hInt := integral_mono_of_nonneg (ae_of_all μ fun x => norm_nonneg
    (compareShapeVariation_manuscriptLiteralFourier fOriginal x -
      compareShapeVariation_manuscriptLiteralFourier C x)) (hA.add hB) (ae_of_all μ hPT)
  change (∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier fOriginal ξ -
    compareShapeVariation_manuscriptLiteralFourier C ξ‖ ∂μ) ≤
    ∫ ξ : E, I*|(F ξ).re-((Θ ξ).re)^2|+(I-vol)*((Θ ξ).re)^2 ∂μ at hInt
  rw [integral_add hA hB,integral_const_mul,integral_const_mul] at hInt
  apply (mul_le_mul_of_nonneg_left hInt hκ).trans_eq
  let A := ∫ ξ : E, |(F ξ).re-((Θ ξ).re)^2| ∂μ
  let B := ∫ ξ : E, ((Θ ξ).re)^2 ∂μ
  change κ*(I*A+(I-vol)*B) = (I/b)*((b*κ)*A)+I/vol-1
  change κ*B=vol⁻¹ at hΘscaledMass
  calc
    _ = I*(κ*A)+(I-vol)*(κ*B) := by ring
    _ = _ := by
      have hCancel : (I/b)*((b*κ)*A) = I*(κ*A) := by
        field_simp [hb.ne']
      have hDiv : (I-vol)*vol⁻¹ = I/vol-1 := by
        rw [← div_eq_mul_inv,sub_div,div_self (show vol ≠ 0 from hVol.ne')]
      rw [hΘscaledMass,hCancel,hDiv]
      ring

end TuranConvex
