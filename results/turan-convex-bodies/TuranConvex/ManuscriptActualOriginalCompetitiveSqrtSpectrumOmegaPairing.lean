module
public import TuranConvex.ManuscriptRealTuranAdmissible
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualRealAdmissibleSpectralDomain
import TuranConvex.ManuscriptActualOriginalNormalizedSpectrumOmegaPairing
import TuranConvex.ManuscriptActualCompetitiveFourierNormalization
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Set Metric
open scoped Pointwise

namespace TuranConvex

public theorem manuscript_actual_original_competitive_sqrt_spectrum_Omega_pairing
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hEven : ∀ x ∈ K, -x ∈ K) (hInt : (interior K).Nonempty)
    (j : EuclideanSpace ℝ (Fin (d+1)) → ℝ) (hj : ManuscriptRealTuranAdmissible K j)
    (hJ : 0 < ∫ x, j x) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let polarK : Set E := {y | H y ≤ 1}
    let m := μ.real polarK / b^2
    let e₀ : sphere (0 : E) 1 := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ : E => (1 : ℂ))) (t • e₀.val)
    let Ω := fun ξ : E => ‖Φ (H ξ)‖
    let J := ∫ x : E, j x ∂μ
    let Q := compareShapeVariation_manuscriptLiteralFourier (fun x : E => (j x : ℂ))
    Real.sqrt J * m ≤ κ * ∫ ξ, Real.sqrt (Q ξ).re * Ω ξ ∂μ := by
  intro E μ B b κ H polarK m e₀ Φ Ω J Q
  have S := manuscript_actual_real_admissible_spectral_domain K hK j hj
  have hQE : Function.Even Q := S.2.2.2.1
  have hQR : ∀ ξ, (Q ξ).im = 0 := S.2.2.2.2.1
  have hQP : ∀ ξ, 0 ≤ (Q ξ).re := S.2.2.2.2.2.1
  have hQI : Integrable Q μ := S.2.2.2.2.2.2.1
  have hjCo := manuscript_turan_admissible_has_compact_support K hK j hj
  obtain ⟨hjC,_,hj0,hjS⟩ := hj
  let jN := fun x : E => ((J⁻¹ : ℝ) : ℂ)*(j x : ℂ)
  let QN := compareShapeVariation_manuscriptLiteralFourier jN
  have hN := manuscript_actual_competitive_fourier_normalization j hjC hjCo hj0 hJ hQI hQR hQP hQE
  have hNC : Continuous jN := hN.1
  have hNCo : HasCompactSupport jN := hN.2.1
  have hNS : Function.support jN ⊆ (2 : ℝ) • K := hN.2.2.2.1.trans hjS
  have hNQ0 : QN 0 = 1 := hN.2.2.2.2.2.2.1
  have hNQI : Integrable QN μ := hN.2.2.2.2.2.1
  have hNQR := hN.2.2.2.2.2.2.2.1
  have hNQP := hN.2.2.2.2.2.2.2.2.1
  have hNQE := hN.2.2.2.2.2.2.2.2.2.1
  have hNP : m ≤ κ * ∫ ξ, Real.sqrt (QN ξ).re * Ω ξ ∂μ :=
    manuscript_actual_original_normalized_spectrum_Omega_pairing K hK hConv hEven hInt jN hNC hNCo
      (hNC.integrable_of_hasCompactSupport hNCo) hNS hNQ0 hNQI hNQR hNQP hNQE
  have hRest (x : E) : (J : ℂ)*jN x = (j x : ℂ) :=
    congrFun hN.2.2.2.2.2.2.2.2.2.2 x
  have hQ (ξ : E) : Q ξ = (J : ℂ)*QN ξ := by
    let k := fun x : E => Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)
    change (∫ x : E, k x * (j x : ℂ) ∂μ) = (J : ℂ) * ∫ x : E, k x * jN x ∂μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun x => (congrArg (fun z : ℂ => k x*z) (hRest x).symm).trans
      (mul_left_comm (k x) _ _)
  have hSq (ξ : E) : Real.sqrt (Q ξ).re * Ω ξ =
      Real.sqrt J * (Real.sqrt (QN ξ).re * Ω ξ) := by
    rw [hQ ξ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Real.sqrt_mul hJ.le,mul_assoc]
  have hIP := mul_le_mul_of_nonneg_left hNP (Real.sqrt_nonneg J)
  simp_rw [hSq]
  rw [integral_const_mul,← mul_assoc,mul_comm κ (Real.sqrt J),mul_assoc]
  exact hIP

end TuranConvex
