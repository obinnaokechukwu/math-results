module
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TuranConvex.ManuscriptPwsRealBasisRegularizer
import TuranConvex.ManuscriptPwsChartedEntireCarrierData
import TuranConvex.ManuscriptPwsPhysicalPositiveIntegralZero
import TuranConvex.ManuscriptPwsRealL1FromCarrier
import TuranConvex.ManuscriptPwsRegularizedSliceZero
import TuranConvex.ManuscriptPwsSincStrip

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_charted_carrier_physical_regularization
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ)
    (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (e : EuclideanSpace ℝ (Fin (d+1))) (hb : ∀ x, b.repr x 0 = inner ℝ e x)
    (hA : AnalyticOnNhd ℂ A univ) {C : ℝ} (hC : 0 ≤ C)
    (hTube : ∀ (x y : EuclideanSpace ℝ (Fin (d+1))),
      let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖A z‖ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖) :
    let f := manuscript_pws_carrier_real_trace A
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun x => manuscript_pws_real_basis_regularizer b ε x * f x)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ v : EuclideanSpace ℝ (Fin (d+1)), 0 < inner ℝ e v - 1 - 4*ε →
      (∫ x : EuclideanSpace ℝ (Fin (d+1)), Complex.exp ((inner ℝ x v : ℝ) * Complex.I) *
        (manuscript_pws_real_basis_regularizer b ε x * f x)) = 0) := by
  let f := manuscript_pws_carrier_real_trace A
  have hf : StronglyMeasurable f := (manuscript_pws_carrier_real_trace_continuous A hA).stronglyMeasurable
  obtain ⟨M, hM, hS⟩ := manuscript_complex_sinc_strip_decay
  let B := A ∘ manuscript_pws_complex_chart_inverse b
  obtain ⟨hReal, hAna, hGrowth⟩ := manuscript_pws_charted_entire_carrier_data A b 0 hC hA hTube
  have hG0 (x : Fin (d+1) → ℝ) :
      ‖B (fun j => (x j : ℂ))‖ ≤ C * (1 + ∑ j, |x j|) := by
    have H := hGrowth x 0 le_rfl
    unfold manuscript_pws_axis_shift at H
    simpa only [ite_self, Complex.ofReal_zero, zero_mul, add_zero, Real.exp_zero, mul_one] using H
  have hL1 (ε : ℝ) (he₀ : 0 < ε) (he₁ : ε ≤ 1) :=
    manuscript_pws_real_basis_regularized_integrable_from_carrier b 0 B f hf
      hM hC he₀ he₁ hS hReal hG0
  refine ⟨hL1, ?_⟩
  intro ε he₀ he₁ v hv
  refine manuscript_pws_literal_positive_integral_zero_of_slices b 0 B f ε v
    hReal (hL1 ε he₀ he₁) ?_
  intro y
  have hδ : 0 < b.repr v 0 - 1 - 4*ε := by rw [hb v]; exact hv
  exact manuscript_pws_regularized_slice_zero B 0 y (fun j => b.repr v j)
    hM hC he₀ he₁ hδ hS (hAna y)
    (fun s t ht => hGrowth ((0 : Fin (d+1)).insertNth s y) t ht)

end TuranConvex
