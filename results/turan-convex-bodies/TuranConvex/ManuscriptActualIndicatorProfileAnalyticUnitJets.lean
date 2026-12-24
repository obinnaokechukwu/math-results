module
public import TuranConvex.ManuscriptActualIndicatorProfileUnitProbability
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TuranConvex.ManuscriptUnitProbabilityNegativePhaseRealJets

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_indicator_profile_analytic_unit_jets
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real K)
    (e : EuclideanSpace ℝ (Fin d))
    (hh : 0 < sSup ((fun x => inner ℝ e x) '' K)) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let h := sSup ((fun x => inner ℝ e x) '' K)
    let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let Ψ := fun t => compareShapeVariation_manuscriptLiteralFourier g ((t/h) • e)
    Ψ 0 = 1 ∧ AnalyticAt ℝ Ψ 0 ∧ ∀ n, ‖iteratedDeriv n Ψ 0‖ ≤ 1 := by
  intro E μ h g Ψ
  let P := fun x : E => inner ℝ e x / h
  let ν := (((μ K)⁻¹) • μ.restrict K).map P
  have H : ν univ = 1 ∧ (∀ᵐ s ∂ν, |s| ≤ 1) ∧
      ∀ t : ℝ, Ψ t = ∫ s, Complex.exp ((-(s*t) : ℝ)*Complex.I) ∂ν :=
    manuscript_actual_indicator_profile_unit_probability K hK hSym hb e hh
  have hEq : Ψ = (fun t : ℝ => ∫ s, Complex.exp ((-(s*t) : ℝ)*Complex.I) ∂ν) :=
    funext H.2.2
  rw [hEq]
  exact manuscript_unit_probability_negative_phase_real_jets ν H.1 H.2.1

end TuranConvex
