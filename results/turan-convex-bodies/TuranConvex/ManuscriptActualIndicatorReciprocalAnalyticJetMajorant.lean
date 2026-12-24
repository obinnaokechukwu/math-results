module
public import TuranConvex.ManuscriptActualIndicatorProfileAnalyticUnitJets
import TuranConvex.ManuscriptScalarReciprocalJetRecurrence
import TuranConvex.ManuscriptFiniteReciprocalJetMajorant

open MeasureTheory Set
open scoped ENNReal

namespace TuranConvex

public theorem manuscript_actual_indicator_reciprocal_analytic_jet_majorant
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K)
    (hb : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real K)
    (e : EuclideanSpace ℝ (Fin d))
    (hh : 0 < sSup ((fun x => inner ℝ e x) '' K))
    (N : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := volume
    let h := sSup ((fun x => inner ℝ e x) '' K)
    let g := K.indicator (fun _ : E => (↑((μ.real K)⁻¹) : ℂ))
    let Ψ := fun t => compareShapeVariation_manuscriptLiteralFourier g ((t/h) • e)
    let q := fun t : ℝ => (Ψ t)⁻¹
    let C := (↑(N+1) : ℝ) * 2^N + 1
    AnalyticAt ℝ q 0 ∧ ∀ n ≤ N, ‖iteratedDeriv n q 0‖ ≤ C^n := by
  intro E μ h g Ψ q C
  obtain ⟨h0,hA,hJ⟩ := manuscript_actual_indicator_profile_analytic_unit_jets K hK hSym hb e hh
  obtain ⟨hqA,hq0,hqrec⟩ := manuscript_scalar_reciprocal_jet_recurrence Ψ hA h0
  have hZ : iteratedDeriv 0 q 0 = 1 := by
    rw [iteratedDeriv_zero]
    exact hq0
  refine ⟨hqA,?_⟩
  exact manuscript_finite_reciprocal_jet_majorant
    (fun n => iteratedDeriv n Ψ 0) (fun n => iteratedDeriv n q 0) hJ hZ hqrec N

end TuranConvex
