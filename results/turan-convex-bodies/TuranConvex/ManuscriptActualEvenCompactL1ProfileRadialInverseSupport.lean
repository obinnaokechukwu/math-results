module
public import TuranConvex.ManuscriptPwsEntireCarrierInverseBallSupport
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import TuranConvex.ManuscriptScalarFourierMomentRadius
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TuranConvex.ManuscriptBoasKacLineSupport
import TuranConvex.ManuscriptBoasKacLineReflection
import TuranConvex.ManuscriptCompactDensityEntireRadialTube
import TuranConvex.ManuscriptScalarFourierCompactDensityParityFactors
import TuranConvex.ManuscriptPwsActualRadialCarrierRealAxis
import TuranConvex.ManuscriptPwsPhysicalL2FromWeightedRadialLine
import Mathlib.Tactic.Ring

open MeasureTheory Set
open FormalMultilinearSeries
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_even_compact_L1_profile_radial_inverse_support
    {d : ℕ} (ρ : ℝ → ℂ) (hρ : Integrable ρ) (hEven : Function.Even ρ)
    (hSupp : Function.support ρ ⊆ Icc (-1) 1)
    (Ψ : ℝ → ℂ)
    (hΨ : ∀ t : ℝ, Ψ t =
      ∫ s : ℝ, ρ s * Complex.exp ((-(s*t) : ℝ) * Complex.I))
    (hWeighted : IntegrableOn (fun t : ℝ => t^d * ‖Ψ t‖^2) (Ioi 0)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ := volume.restrict (Icc (-1 : ℝ) 1)
    let c := manuscript_scalar_fourier_moment_coefficient μ ρ
    let A := ofScalarsSum (E := ℂ) (fun n => c (2*n))
    let U := fun z : Fin (d+1) → ℂ => A (∑ j, (z j)^2)
    let T := manuscript_pws_carrier_real_trace U
    (∀ x : E, T x = Ψ ‖x‖) ∧
      ∃ hT : MemLp T 2 volume,
        (manuscript_literalFourier_actual_Lp2_equiv (d+1)).symm (hT.toLp T) =ᵐ[
          (volume : Measure E).restrict {x | 1 < ‖x‖}] (fun _ => 0) := by
  intro E μ c A U T
  have hμ : ∀ᵐ x ∂μ, |x| ≤ 1 := manuscript_boas_kac_line_support
  have hρμ : Integrable ρ μ := hρ.integrableOn
  let F : ℂ → ℂ := fun w => ∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*w) ∂μ
  have hFn (w : ℂ) : F (-w) = F w := by
    let L : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
    have h := manuscript_boas_kac_line_reflection.integral_comp'
      (f := L.toMeasurableEquiv) (fun x : ℝ => ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*w))
    change (∫ x, ρ (-x) * Complex.exp (((-((-x:ℝ):ℂ))*Complex.I)*w) ∂μ) = F w at h
    refine Eq.trans ?_ h
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*(-w)) =
        ρ (-x) * Complex.exp (((-((-x:ℝ):ℂ))*Complex.I)*w)
      have hPhase : ((-(x:ℂ))*Complex.I)*(-w) = ((x:ℂ)*Complex.I)*w := by ring
      rw [hEven x, Complex.ofReal_neg, neg_neg, hPhase]
  have hFR (t : ℝ) : F (t : ℂ) = Ψ t := by
    rw [hΨ t]
    change (∫ x, ρ x * Complex.exp (((-(x:ℂ))*Complex.I)*(t:ℂ))
      ∂(volume.restrict (Icc (-1 : ℝ) 1))) = _
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hx]
        have H : ((-(x:ℂ))*Complex.I)*(t:ℂ) = ((↑(-(x*t)) : ℂ)*Complex.I) := by
          push_cast
          ring
        rw [H]
      · have hz : ρ x = 0 := by
          by_contra hn
          exact hx (hSupp hn)
        rw [indicator_of_notMem hx]
        change (0 : ℂ) = ρ x * Complex.exp ((-(x*t) : ℝ)*Complex.I)
        rw [hz,zero_mul]
  have hAf : ∀ w : ℂ, F w = A (w^2) :=
    ((manuscript_scalar_fourier_compact_density_parity_factors μ ρ hρμ hμ).1 hFn).1
  have hTψ (x : E) : T x = Ψ ‖x‖ :=
    (manuscript_even_factor_on_real_carrier F A hAf x).trans (hFR ‖x‖)
  obtain ⟨hU, hTube⟩ := (manuscript_compact_density_entire_radial_tube (d+1) μ ρ hρμ hμ).1 hFn
  have hTC := manuscript_pws_carrier_real_trace_continuous U hU
  have hw : IntegrableOn
      (fun t : ℝ => t^(Module.finrank ℝ E-1) • ‖Ψ t‖^2) (Ioi 0) := by
    have hdim : Module.finrank ℝ E - 1 = d :=
      (congrArg (fun m : ℕ => m - 1)
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d+1))).trans (Nat.add_sub_cancel d 1)
    rw [hdim]
    exact hWeighted
  have hT : MemLp T 2 volume :=
    manuscript_physical_MemLp2_of_weighted_radial_square_dominator volume T hTC
      (fun t => ‖Ψ t‖^2) hw (fun x => le_of_eq (congrArg (fun z : ℂ => ‖z‖^2) (hTψ x)))
  let C := ∫ x, ‖ρ x‖ ∂μ
  have hC : 0 ≤ C := integral_nonneg fun x => norm_nonneg (ρ x)
  refine ⟨hTψ,hT, manuscript_pws_entire_carrier_inverse_ae_zero_outside_unit_ball
    U hU hT (C := C) hC ?_⟩
  intro x y
  let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
  calc
    ‖U z‖ ≤ C * Real.exp ‖y‖ := hTube x y
    _ = (C * 1) * Real.exp ‖y‖ := by rw [mul_one]
    _ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg z)) hC)
        (Real.exp_nonneg _)

end TuranConvex
