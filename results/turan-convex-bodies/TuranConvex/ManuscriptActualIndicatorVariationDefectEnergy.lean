module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorVariationCrossOne
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import TuranConvex.ManuscriptSpectralDefectRowAndIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- The manuscript's actual p=0 defect identity (lines 994–997), with
the original weighted angular law and normalized literal Fourier profiles. -/
public theorem manuscript_actual_indicator_variation_defect_energy
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hSym : ∀ x ∈ X, -x ∈ X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) :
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
    Integrable A ω ∧ (∫ θ, A θ ∂ω) = b / μ.real X - ω.real univ := by
  intro E μ B b ν σ S e h ω Θ ψ Φ κ A
  let Y := fun θ : S => κ * ∫ ξ : E, ‖ψ θ ‖ξ‖‖^2 ∂μ
  obtain ⟨hY,hYeq,hΨ,_,hΦ,hΦsq,hω⟩ :=
    manuscript_actual_indicator_profile_energies_for_defect X hX hHalf hTop
  let _ : IsFiniteMeasure ω := hω
  let F := fun (θ : S) (ξ : E) => ψ θ ‖ξ‖
  let G := fun (ξ : E) => Φ ‖ξ‖
  have hFSq : ∀ᵐ θ : S ∂ω, Integrable (fun ξ : E => ‖F θ ξ‖^2) μ := hΨ
  have hGSq : Integrable (fun ξ : E => ‖G ξ‖^2) μ := hΦ
  have hGval : κ * (∫ ξ : E, ‖G ξ‖^2 ∂μ) = 1 := hΦsq
  have hCross : ∀ᵐ θ : S ∂σ, κ * (∫ ξ : E, (F θ ξ * conj (G ξ)).re ∂μ) = 1 :=
    manuscript_actual_indicator_variation_cross_one_ae X hX hSym hHalf hTop
  have hωσ : ω ≪ σ := withDensity_absolutelyContinuous σ _
  have hCrossActual : ∀ᵐ θ : S ∂ω, κ * (∫ ξ : E, (F θ ξ * conj (G ξ)).re ∂μ) = 1 :=
    hωσ.ae_le hCross
  let DX : E → ℂ := X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ))
  have hXI : Integrable DX :=
    memLp_one_iff_integrable.1
      (memLp_indicator_const 1 hX.isClosed.measurableSet.nullMeasurableSet _
        (.inr hX.measure_lt_top.ne))
  have hΘC : Continuous Θ :=
    (compareShapeVariation_literalFourier_continuous_bounded DX hXI).1
  have hFC (θ : S) : Continuous (F θ) :=
    hΘC.comp ((continuous_norm.div_const (h θ)).smul
      (continuous_const : Continuous (fun _ : E => (θ : E))))
  let D0 := B.indicator (fun _ : E => (1 : ℂ))
  have hBtop : μ B ≠ ∞ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hD0 : Integrable D0 := memLp_one_iff_integrable.1
    (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hΦC : Continuous Φ :=
    (continuous_const : Continuous (fun _ : ℝ => Complex.ofReal b⁻¹)).mul
      ((compareShapeVariation_literalFourier_continuous_bounded D0 hD0).1.comp
        ((continuous_id : Continuous (id : ℝ → ℝ)).smul
          (continuous_const : Continuous (fun _ : ℝ => (e : E)))))
  have hGC : Continuous G := hΦC.comp continuous_norm
  have hETA : A =ᵐ[ω] fun θ => Y θ - 1 := by
    filter_upwards [hFSq,hCrossActual] with θ hf hι
    exact manuscript_spectral_defect_row_eq_sub_one μ κ (F θ) G
      (hFC θ).aestronglyMeasurable hGC.aestronglyMeasurable hf hGSq hGval hι
  exact manuscript_integral_defect_of_ae_sub_one ω A Y (b / μ.real X) hY hYeq hETA

end TuranConvex
