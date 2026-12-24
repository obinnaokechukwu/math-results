module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TuranConvex.ManuscriptPhysicalFourierOrthogonalCovariance
import TuranConvex.ManuscriptLiteralFourierInversePair

open MeasureTheory Set
open scoped ComplexConjugate

namespace TuranConvex

public theorem manuscript_actual_normalized_indicator_volume_phase_and_symmetry
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1)))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).real K) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let Θ := compareShapeVariation_manuscriptLiteralFourier g
    Integrable g ∧ Function.support g ⊆ K ∧ Θ 0 = 1 ∧
      Function.Even Θ ∧ ∀ ξ, conj (Θ ξ) = Θ ξ := by
  intro E μ g Θ
  let b : ℝ := μ.real K
  let c : ℂ := (↑(b⁻¹) : ℂ)
  have hmeas := hK.isClosed.measurableSet
  have htop : μ K ≠ Top.top := hK.measure_lt_top.ne
  have hI : Integrable g :=
    memLp_one_iff_integrable.1 (memLp_indicator_const 1 hmeas.nullMeasurableSet c (.inr htop))
  have hG : Function.support g ⊆ K := by
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx) (indicator_of_notMem hn _)
  have hEven : Function.Even g := by
    intro x
    change K.indicator (fun _ : E => c) (-x) = K.indicator (fun _ : E => c) x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem (hSym x hx), indicator_of_mem hx]
    · have hnx : -x ∉ K := fun H => hx (by simpa only [neg_neg] using hSym (-x) H)
      rw [indicator_of_notMem hnx, indicator_of_notMem hx]
  have hConj : (fun x : E => conj (g x)) = g := by
    funext x
    change conj (K.indicator (fun _ : E => c) x) = K.indicator (fun _ : E => c) x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact Complex.conj_ofReal _
    · rw [indicator_of_notMem hx,map_zero]
  have hΘ₀ : Θ 0 = 1 := by
    change compareShapeVariation_manuscriptLiteralFourier g 0 = 1
    rw [compareShapeVariation_manuscriptLiteralFourier]
    have he : (fun x : E => Complex.exp ((↑(-inner ℝ x 0) : ℂ)*Complex.I)*g x) = g := by
      funext x
      rw [inner_zero_right,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    rw [he]
    change (∫ x, K.indicator (fun _ : E => c) x ∂μ) = 1
    rw [integral_indicator hmeas, setIntegral_const]
    change b • (↑(b⁻¹) : ℂ) = 1
    rw [Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hb.ne', Complex.ofReal_one]
  have hΘeven : Function.Even Θ := by
    intro ξ
    let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    have H := manuscript_physical_fourier_integral_orthogonal_covariance L g ξ (-1)
    change (∫ x : E, Complex.exp ((↑((-1:ℝ)*inner ℝ x ξ) : ℂ)*Complex.I)*g (-x)) =
      ∫ x : E, Complex.exp ((↑((-1:ℝ)*inner ℝ x (-ξ)) : ℂ)*Complex.I)*g x at H
    simp only [neg_one_mul] at H
    calc
      Θ (-ξ) = ∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*g (-x) := H.symm
      _ = Θ ξ := by
        change _ = ∫ x : E, Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*g x
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*g (-x) =
            Complex.exp ((↑(-inner ℝ x ξ) : ℂ)*Complex.I)*g x
          rw [hEven x]
  refine ⟨hI,hG,hΘ₀,hΘeven,?_⟩
  intro ξ
  have H := manuscript_literalFourier_conj_positive_phase g ξ
  rw [hConj] at H
  have hPhase : (∫ x : E, Complex.exp ((↑(inner ℝ x ξ) : ℂ)*Complex.I)*g x) =
      Θ (-ξ) := by
    change _ = ∫ x : E, Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ)*Complex.I)*g x
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp ((↑(inner ℝ x ξ) : ℂ)*Complex.I)*g x =
        Complex.exp ((↑(-inner ℝ x (-ξ)) : ℂ)*Complex.I)*g x
      rw [inner_neg_right,neg_neg]
  exact H.trans (hPhase.trans (hΘeven ξ))

end TuranConvex
