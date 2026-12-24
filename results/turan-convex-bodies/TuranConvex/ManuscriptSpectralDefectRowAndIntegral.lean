module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Exact spectral defect algebra at one row; the cross is genuinely L¹
because both given Fourier profiles have their measured square domains. -/
public theorem manuscript_spectral_defect_row_eq_sub_one
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (κ : ℝ) (f g : E → ℂ)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ξ => ‖f ξ‖^2) μ)
    (hg : Integrable (fun ξ => ‖g ξ‖^2) μ)
    (hG : κ * (∫ ξ, ‖g ξ‖^2 ∂μ) = 1)
    (hCross : κ * (∫ ξ, (f ξ * conj (g ξ)).re ∂μ) = 1) :
    κ * (∫ ξ, ‖f ξ - g ξ‖^2 ∂μ) = κ * (∫ ξ, ‖f ξ‖^2 ∂μ) - 1 := by
  have hMem (Z : E → ℂ) (hZM : AEStronglyMeasurable Z μ)
      (hZI : Integrable (fun ξ => ‖Z ξ‖^2) μ) : MemLp Z 2 μ := by
    apply (integrable_norm_rpow_iff hZM
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)).mp
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    simpa only [h2r,Real.rpow_two] using hZI
  let j := fun ξ => (f ξ * conj (g ξ)).re
  have hf2 := hMem f hfm hf
  have hg2 := hMem g hgm hg
  have hj : Integrable j μ := (hf2.integrable_mul hg2.star).re
  have hInner :
      (∫ ξ, ‖f ξ - g ξ‖^2 ∂μ) =
        (∫ ξ, ‖f ξ‖^2 ∂μ) + (∫ ξ, ‖g ξ‖^2 ∂μ) - 2*(∫ ξ, j ξ ∂μ) := by
    calc
      _ = ∫ ξ, (‖f ξ‖^2 + ‖g ξ‖^2) - 2*j ξ ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ fun ξ => by
          simpa only [j,Complex.sq_norm] using Complex.normSq_sub (f ξ) (g ξ)
      _ = (∫ ξ, ‖f ξ‖^2 + ‖g ξ‖^2 ∂μ) - (∫ ξ, 2*j ξ ∂μ) := by
        have hSum : Integrable (fun ξ : E => ‖f ξ‖^2 + ‖g ξ‖^2) μ := hf.add hg
        exact integral_sub hSum (hj.const_mul 2)
      _ = _ := by
        have hAdd : (∫ ξ, ‖f ξ‖^2 + ‖g ξ‖^2 ∂μ) =
            (∫ ξ, ‖f ξ‖^2 ∂μ) + (∫ ξ, ‖g ξ‖^2 ∂μ) := integral_add hf hg
        have hTwice : (∫ ξ, 2*j ξ ∂μ) = 2*(∫ ξ, j ξ ∂μ) := integral_const_mul _ _
        rw [hAdd,hTwice]
  rw [hInner]
  have hJ : κ * (∫ ξ, j ξ ∂μ) = 1 := hCross
  calc
    _ = κ*(∫ ξ, ‖f ξ‖^2 ∂μ) + κ*(∫ ξ, ‖g ξ‖^2 ∂μ) - 2*(κ*(∫ ξ, j ξ ∂μ)) := by ring
    _ = _ := by
      rw [hG,hJ]
      ring

/-- Integrate the exact row identity with the same finite angular measure. -/
public theorem manuscript_integral_defect_of_ae_sub_one
    {S : Type*} [MeasurableSpace S] (ω : Measure S) [IsFiniteMeasure ω]
    (A Y : S → ℝ) (b : ℝ)
    (hY : Integrable Y ω) (hYval : (∫ θ, Y θ ∂ω) = b)
    (hA : A =ᵐ[ω] fun θ => Y θ - 1) :
    Integrable A ω ∧ (∫ θ, A θ ∂ω) = b - ω.real Set.univ := by
  have hOne : Integrable (fun _ : S => (1 : ℝ)) ω := integrable_const 1
  refine ⟨(integrable_congr hA).2 (hY.sub hOne), ?_⟩
  rw [integral_congr_ae hA,integral_sub hY hOne,hYval,integral_const,smul_eq_mul,mul_one]

end TuranConvex
