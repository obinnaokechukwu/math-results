module
public import TuranConvex.CompareShapeVariationLiteralAutocorrelationShear
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Bound
import TuranConvex.CompareShapeVariationLiteralAutocorrelationL2Continuous
import TuranConvex.CompareShapeVariationLiteralAutocorrelationSquare
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_indicator_autocorrelation_body_data
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let vol := μ.real K
    let ρ := K.indicator (fun _ : E => (1 : ℝ))
    let R := compareShapeVariation_literalAutocorrelation (fun x : E => (ρ x : ℂ))
    MemLp ρ 2 μ ∧ Continuous R ∧ HasCompactSupport R ∧ (∀ x, (R x).im = 0) ∧
      Function.support R ⊆ (2 : ℝ) • K ∧ R 0 = (vol : ℂ) ∧
      (∫ x, R x ∂μ) = ((vol^2 : ℝ) : ℂ) := by
  intro E μ vol ρ R
  have hm := hK.measurableSet
  have hFin : μ K ≠ ∞ := hK.measure_lt_top.ne
  have hRho₂ : MemLp ρ 2 μ := memLp_indicator_const 2 hm.nullMeasurableSet 1 (.inr hFin)
  have hRho₁ : Integrable ρ :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hm.nullMeasurableSet 1 (.inr hFin))
  have hEqρ : (fun x : E => (ρ x : ℂ)) = K.indicator (fun _ : E => (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [ρ,indicator_of_mem hx,Complex.ofReal_one]
    · simp only [ρ,indicator_of_notMem hx,Complex.ofReal_zero]
  have hRhoC₂ : MemLp (fun x : E => (ρ x : ℂ)) 2 μ := by
    rw [hEqρ]
    exact memLp_indicator_const 2 hm.nullMeasurableSet 1 (.inr hFin)
  have hRC : Continuous R :=
    compareShapeVariation_literalAutocorrelation_l2_continuous _ hRhoC₂
  have hRs : Function.support R ⊆ (2 : ℝ) • K := by
    intro z hz
    by_contra hs
    have hZ (y : E) : (ρ (y+z) : ℂ) * conj (ρ y : ℂ) = 0 := by
      by_cases hy : y ∈ K
      · by_cases hyz : y+z ∈ K
        · exfalso
          have H : ((1/2 : ℝ) • (y+z) + (1/2 : ℝ) • (-y)) ∈ K :=
            hConv hyz (hSym y hy) (by norm_num) (by norm_num) (by norm_num)
          have H' : (1/2 : ℝ) • z ∈ K := by
            rw [← smul_add] at H
            have hAdd : (y+z)+(-y)=z := by abel
            rwa [hAdd] at H
          apply hs
          exact ⟨(1/2 : ℝ) • z,H',by
            change (2 : ℝ) • ((1/2 : ℝ) • z) = z
            rw [smul_smul]
            norm_num⟩
        · simp only [ρ,indicator_of_notMem hyz,Complex.ofReal_zero,zero_mul]
      · simp only [ρ,indicator_of_notMem hy,Complex.ofReal_zero,map_zero,mul_zero]
    have hRz : R z = 0 := by
      change (∫ y : E, (ρ (y+z) : ℂ)*conj (ρ y : ℂ) ∂μ) = 0
      simp only [hZ,integral_zero]
    exact Function.mem_support.mp hz hRz
  have hRco : HasCompactSupport R := by
    apply (hK.image (continuous_const_smul (2 : ℝ))).of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ (hK.image (continuous_const_smul (2 : ℝ))).isClosed
    exact hRs
  have hRr (z : E) : (R z).im = 0 := by
    change (∫ y : E, (ρ (y+z) : ℂ)*conj (ρ y : ℂ) ∂μ).im = 0
    simp only [Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_im]
  have hρmass : (∫ x : E, ρ x ∂μ) = vol := by
    change (∫ x : E, K.indicator (fun _ : E => (1 : ℝ)) x ∂μ) = _
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have hρenergy : (∫ x : E, ‖(ρ x : ℂ)‖^2 ∂μ) = vol := by
    have H : (fun x : E => ‖(ρ x : ℂ)‖^2) = ρ := by
      funext x
      by_cases hx : x ∈ K
      · simp only [ρ,indicator_of_mem hx,Complex.ofReal_one,norm_one,one_pow]
      · simp only [ρ,indicator_of_notMem hx,Complex.ofReal_zero,norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [H,hρmass]
  have hR0 := (compareShapeVariation_literalAutocorrelation_l2_bound _ hRhoC₂).1
  rw [hρenergy] at hR0
  have hF0 : compareShapeVariation_manuscriptLiteralFourier (fun x : E => (ρ x : ℂ)) 0 = (vol : ℂ) := by
    change (∫ x : E, Complex.exp ((↑(-inner ℝ x 0) : ℂ)*Complex.I)*(ρ x : ℂ) ∂μ) = _
    simp only [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    rw [integral_complex_ofReal,hρmass]
  have hRI := compareShapeVariation_literalFourierAutocorrelation_square
    (fun x : E => (ρ x : ℂ)) hRho₁.ofReal 0
  rw [hF0,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two] at hRI
  change (∫ x : E, Complex.exp ((↑(-inner ℝ x 0) : ℂ)*Complex.I)*R x ∂μ) = _ at hRI
  simp only [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] at hRI
  exact ⟨hRho₂,hRC,hRco,hRr,hRs,hR0,hRI⟩

end TuranConvex
