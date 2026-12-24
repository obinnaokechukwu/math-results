module
public import TuranConvex.ManuscriptRealTuranAdmissible
import TuranConvex.ManuscriptActualIndicatorAutocorrelationBodyData
import TuranConvex.ManuscriptRealAutocorrelationPositiveDefinite
public import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Metric
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_indicator_competitor_attains_body_volume
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hVol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K ∈ manuscriptRealTuranMasses K := by
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ : Measure E := volume
  let vol := μ.real K
  let ρ := K.indicator (fun _ : E => (1 : ℝ))
  let R := compareShapeVariation_literalAutocorrelation (fun x : E => (ρ x : ℂ))
  let f := fun x : E => vol⁻¹*(R x).re
  obtain ⟨hρ₂,hRC,hRCo,_hRreal,hRS,hR0,hRI⟩ :=
    manuscript_actual_indicator_autocorrelation_body_data K hK hConv hSym
  have hCont : Continuous f := continuous_const.mul (Complex.continuous_re.comp hRC)
  have hNonneg : 0 ≤ vol⁻¹ := inv_nonneg.mpr hVol.le
  have hPD : ManuscriptRealPositiveDefinite f := manuscript_real_positive_definite_const_mul
    (manuscript_real_autocorrelation_positive_definite ρ hρ₂) vol⁻¹ hNonneg
  have hf0 : f 0 = 1 := by
    change vol⁻¹*(R 0).re=1
    have HR : R 0 = (vol : ℂ) := hR0
    rw [HR,Complex.ofReal_re,inv_mul_cancel₀ hVol.ne']
  have hSupp : Function.support f ⊆ (2 : ℝ) • K := by
    intro x hx
    apply hRS
    apply Function.mem_support.mpr
    intro he
    apply Function.mem_support.mp hx
    change vol⁻¹*(R x).re=0
    have he' : R x = 0 := he
    rw [he',Complex.zero_re,mul_zero]
  have hRIntegrable : Integrable R μ := hRC.integrable_of_hasCompactSupport hRCo
  have hFInt : (∫ x : E, f x ∂μ) = vol := by
    change (∫ x : E, vol⁻¹*(R x).re ∂μ) = vol
    have hRe : (∫ x : E, (R x).re ∂μ) = (∫ x : E, R x ∂μ).re :=
      Complex.reCLM.integral_comp_comm hRIntegrable
    have hRI' : (∫ x : E, R x ∂μ) = ((vol^2 : ℝ) : ℂ) := hRI
    rw [integral_const_mul,hRe,hRI',Complex.ofReal_re,pow_two,← mul_assoc,inv_mul_cancel₀ hVol.ne',one_mul]
  exact ⟨f,⟨hCont,hPD,hf0,hSupp⟩,hFInt⟩

end TuranConvex
