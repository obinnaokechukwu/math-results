module
public import TuranConvex.ManuscriptRealPositiveDefiniteEvenAbsLeOne
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptRealPositiveDefiniteWeightedCharacterIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_positive_definite_weighted_density_test
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hf0 : f 0 = 1)
    (hPD : ManuscriptRealPositiveDefinite f)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (hρm : Measurable ρ) (hρ : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hMass : 0 < ∫ x, ρ x)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    0 ≤ ∫ p : E × E, ρ p.1 * ρ p.2 * ((f (p.1-p.2) : ℂ)*
      Complex.exp ((↑(-inner ℝ (p.1-p.2) ξ) : ℂ)*Complex.I)).re ∂(μ.prod μ) := by
  intro E μ
  let M := ∫ x, ρ x
  let w := fun x : E => Real.toNNReal (M⁻¹*ρ x)
  let ν := μ.withDensity (fun x => (w x : ℝ≥0∞))
  have hwM : Measurable w := (measurable_const.mul hρm).real_toNNReal
  have hD (x : E) : 0 ≤ M⁻¹*ρ x := mul_nonneg (inv_nonneg.mpr hMass.le) (hρ0 x)
  have hν : ν univ = 1 := by
    change μ.withDensity (fun x => ENNReal.ofReal (M⁻¹*ρ x)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hρ.const_mul M⁻¹) (ae_of_all μ hD),integral_const_mul]
    change ENNReal.ofReal (M⁻¹*M) = _
    rw [inv_mul_cancel₀ hMass.ne',ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := ⟨hν⟩
  let K := fun p : E × E => ((f (p.1-p.2) : ℂ)*
    Complex.exp ((↑(-inner ℝ (p.1-p.2) ξ) : ℂ)*Complex.I)).re
  have H : 0 ≤ ∫ p, K p ∂(ν.prod ν) :=
    manuscript_real_positive_definite_weighted_character_integral f hf hf0 hPD ν ξ
  have hProd : ν.prod ν = (μ.prod μ).withDensity (fun p : E × E => ((w p.1 * w p.2 : NNReal) : ℝ≥0∞)) := by
    change (μ.withDensity (fun x => (w x : ℝ≥0∞))).prod
        (μ.withDensity (fun x => (w x : ℝ≥0∞))) = _
    simpa only [ENNReal.coe_mul] using
      (prod_withDensity (μ := μ) (ν := μ) hwM.coe_nnreal_ennreal hwM.coe_nnreal_ennreal)
  have hW : Measurable (fun p : E × E => w p.1 * w p.2) :=
    (hwM.comp measurable_fst).mul (hwM.comp measurable_snd)
  rw [hProd,integral_withDensity_eq_integral_smul hW K] at H
  have hPt (p : E × E) : (w p.1*w p.2 : NNReal) • K p =
      (M⁻¹*M⁻¹) * (ρ p.1*ρ p.2*K p) := by
    rw [NNReal.smul_def,NNReal.coe_mul]
    change (↑(Real.toNNReal (M⁻¹*ρ p.1))*↑(Real.toNNReal (M⁻¹*ρ p.2)) : ℝ)*K p = _
    rw [Real.coe_toNNReal _ (hD _),Real.coe_toNNReal _ (hD _)]
    ring
  have HI : (∫ p, (w p.1*w p.2 : NNReal) • K p ∂(μ.prod μ)) =
      (M⁻¹*M⁻¹)*(∫ p, ρ p.1*ρ p.2*K p ∂(μ.prod μ)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hPt)
  rw [HI] at H
  exact nonneg_of_mul_nonneg_right H (mul_pos (inv_pos.mpr hMass) (inv_pos.mpr hMass))

end TuranConvex
