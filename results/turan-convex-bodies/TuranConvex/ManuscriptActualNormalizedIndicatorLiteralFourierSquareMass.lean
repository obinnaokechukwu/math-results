module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.CompareShapeVariationManuscriptLiteralFourierParseval
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_actual_normalized_indicator_literal_Fourier_square_mass
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real K) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let V := μ.real K
    let b := μ.real (closedBall (0 : E) 1)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (K.indicator (fun _ : E => (↑(V⁻¹) : ℂ)))
    Integrable (fun ξ : E => ‖Θ ξ‖^2) μ ∧
      (b * ((2*Real.pi)^d)⁻¹) * (∫ ξ : E, ‖Θ ξ‖^2 ∂μ) = b/V := by
  intro E μ V b Θ
  let c : ℂ := (V⁻¹ : ℝ)
  let G := K.indicator (fun _ : E => c)
  have hKμ : μ K < ⊤ := hK.measure_lt_top
  have hm := hK.isClosed.measurableSet
  have hG₂ : MemLp G 2 μ := memLp_indicator_const 2 hm.nullMeasurableSet c (.inr hKμ.ne)
  have hG₁ : Integrable G :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hm.nullMeasurableSet c (.inr hKμ.ne))
  obtain ⟨hI,hP⟩ := compareShapeVariation_manuscriptLiteralFourier_parseval G hG₁ hG₂
  have hPhys : (∫ x : E, ‖G x‖^2 ∂μ) = V⁻¹ := by
    have hPoint : (fun x : E => ‖G x‖^2) = K.indicator (fun _ : E => (V⁻¹)^2) := by
      funext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        change ‖K.indicator (fun _ : E => c) x‖^2 = _
        rw [indicator_of_mem hx]
        change ‖((V⁻¹ : ℝ) : ℂ)‖^2 = _
        rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
      · rw [indicator_of_notMem hx]
        change ‖K.indicator (fun _ : E => c) x‖^2 = _
        rw [indicator_of_notMem hx,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hPoint,integral_indicator hm,setIntegral_const]
    change V*(V⁻¹)^2 = V⁻¹
    rw [pow_two,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
  refine ⟨hI,?_⟩
  change (b * ((2*Real.pi)^d)⁻¹) *
    (∫ ξ : E, ‖compareShapeVariation_manuscriptLiteralFourier G ξ‖^2 ∂μ) = _
  rw [mul_assoc,← hP,hPhys,← div_eq_mul_inv]

end TuranConvex
