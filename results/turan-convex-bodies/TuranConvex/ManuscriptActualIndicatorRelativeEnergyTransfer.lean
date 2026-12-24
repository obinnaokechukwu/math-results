module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorVariationDefectEnergy
import TuranConvex.ManuscriptActualIndicatorVariationDefectMeasurable
import TuranConvex.ManuscriptActualComparisonSupportBounds
import TuranConvex.ManuscriptActualOriginalPolarVolumeAndWeightMass
import TuranConvex.ManuscriptActualRelativeWeightEnergyTransfer

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- Literal weighted-to-unweighted transfer of the actual p=0
indicator defect energy, using the actual weighted identity and the
literal original support density. No unweighted energy integrability
or unweighted O(s²) hypothesis is supplied. -/
public theorem manuscript_actual_indicator_relative_energy_transfer
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hc : Convex ℝ X) (hSym : ∀ x ∈ X, -x ∈ X) (hInterior : (interior X).Nonempty)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) (δ : ℝ) (hδ : δ ≤ 1/2) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let ω := σ.withDensity (fun θ => ↑(Real.toNNReal (((h θ)^(d+1))⁻¹)))
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e : E))
    let κ := b * ((2 * Real.pi)^(d+1))⁻¹
    let A := fun θ : S => κ * ∫ ξ : E, ‖ψ θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ
    let W := b/μ.real X-(∫ θ : S, ((h θ)^(d+1))⁻¹ ∂σ)
    (∀ θ : S, |((h θ)^(d+1))⁻¹-1| ≤ δ) →
    Integrable A ω ∧ Integrable A σ ∧ (∫ θ,A θ ∂ω)=W ∧
      (∫ θ,A θ ∂σ) ≤ 2*W ∧
      |W-(∫ θ,A θ ∂σ)| ≤ δ*(∫ θ,A θ ∂σ) := by
  intro E μ B b ν σ S e h ω Θ ψ Φ κ A W hClose
  obtain ⟨hAc,hAeq⟩ := manuscript_actual_indicator_variation_defect_energy X hX hSym hHalf hTop
  obtain ⟨hAm,hAn⟩ := manuscript_actual_indicator_variation_defect_measurable_nonneg X hX hHalf hTop
  obtain ⟨hhC,hhr⟩ := manuscript_actual_comparison_support_bounds X hX hHalf hTop
  have hh (θ : S) : 0 < h θ := (half_pos zero_lt_one).trans_le (hhr θ).1
  have hTrans := manuscript_actual_relative_weight_energy_transfer h A hhC hh hAm hAn δ hδ hClose hAc
  let H : S → ℝ := fun θ => sSup ((fun y : E => inner ℝ y (θ:E)) '' X)
  have hSymH : H = h := by
    funext θ
    change sSup ((fun y : E => inner ℝ y (θ:E)) '' X) =
      sSup ((fun y : E => inner ℝ (θ:E) y) '' X)
    simp only [real_inner_comm (θ:E)]
  have hMass := manuscript_actual_original_polar_volume_and_weight_mass X hX hc hSym hInterior
  let P : Set E := {y | sSup ((fun z : E => inner ℝ z y) '' X) ≤ 1}
  have hPolarVol : μ.real P/b = (∫ θ:S, ((H θ)^(d+1))⁻¹ ∂σ) := hMass.2.2.2.1
  have hωMass : (σ.withDensity (fun θ:S => ENNReal.ofReal (((H θ)^(d+1))⁻¹))).real univ =
      μ.real P/b := hMass.2.2.2.2
  rw [hSymH] at hPolarVol hωMass
  have hωMass' : ω.real univ = (∫ θ:S, ((h θ)^(d+1))⁻¹ ∂σ) :=
    hωMass.trans hPolarVol
  have hWeighted : (∫ θ,A θ ∂ω)=W := by
    change (∫ θ,A θ ∂ω)= b/μ.real X-(∫ θ:S, ((h θ)^(d+1))⁻¹ ∂σ)
    rw [hAeq,hωMass']
  obtain ⟨hI,hBound,hErr⟩ := hTrans
  change (∫ θ,A θ ∂σ) ≤ 2*(∫ θ,A θ ∂ω) at hBound
  change |(∫ θ,A θ ∂ω)-(∫ θ,A θ ∂σ)| ≤ δ*(∫ θ,A θ ∂σ) at hErr
  rw [hWeighted] at hBound hErr
  exact ⟨hAc,hI,hWeighted,hBound,hErr⟩

end TuranConvex
