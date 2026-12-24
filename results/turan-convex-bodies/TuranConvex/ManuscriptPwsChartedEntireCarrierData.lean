module
public import TuranConvex.ManuscriptPwsCarrierRealTrace
public import TuranConvex.ManuscriptPwsBasisInverseRealRepresentative
public import TuranConvex.ManuscriptPwsAxisChartCarrierOrientedGrowth
public import TuranConvex.ManuscriptPwsChartInverseAnalytic

open Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_pws_charted_entire_carrier_data
    {d : ℕ} (A : (Fin (d+1) → ℂ) → ℂ)
    (b : OrthonormalBasis (Fin (d+1)) ℝ (EuclideanSpace ℝ (Fin (d+1))))
    (e : Fin (d+1)) {C : ℝ} (hC : 0 ≤ C) (ha : AnalyticOnNhd ℂ A univ)
    (hTube : ∀ (x y : EuclideanSpace ℝ (Fin (d+1))),
      let z : Fin (d+1) → ℂ := fun j => (x j : ℂ) + Complex.I * (y j : ℂ)
      ‖A z‖ ≤ C * (1 + ‖z‖) * Real.exp ‖y‖) :
    let Ac := A ∘ manuscript_pws_complex_chart_inverse b
    let f := manuscript_pws_carrier_real_trace A
    (∀ x, Ac (fun j => (b.repr x j : ℂ)) = f x) ∧
    (∀ y : Fin d → ℝ, ∀ z, AnalyticAt ℂ (fun u => Ac (manuscript_pws_insert_axis e y u)) z) ∧
    (∀ (x : Fin (d+1) → ℝ) (t : ℝ), 0 ≤ t →
      ‖Ac (manuscript_pws_axis_shift e x t)‖ ≤ (C * (1+t+∑ j, |x j|)) * Real.exp t) := by
  dsimp only
  refine ⟨?_, ?_, fun x t ht => manuscript_pws_chart_carrier_oriented_growth A b e x hC ht hTube⟩
  · intro x
    exact congrArg A (manuscript_pws_complex_chart_inverse_real b x)
  · intro y z
    let L : ℂ → (Fin (d+1) → ℂ) := fun u => manuscript_pws_complex_chart_inverse b
      (manuscript_pws_insert_axis e y u)
    have hL : AnalyticAt ℂ L z := manuscript_pws_chart_inverse_insert_axis_analytic b e y z
    have hA : AnalyticAt ℂ A (L z) := ha (L z) (mem_univ _)
    have H : AnalyticAt ℂ (A ∘ L) z := hA.comp hL
    exact H

end TuranConvex
