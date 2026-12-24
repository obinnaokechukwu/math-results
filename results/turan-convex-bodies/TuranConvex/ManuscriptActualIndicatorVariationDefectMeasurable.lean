module
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorProfileEnergiesForDefect
import TuranConvex.CompareShapeVariationLiteralFourierContinuousBounded
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TuranConvex

/-- The literal measurable, nonnegative angular defect for p=0. The same
observable is used under normalized sphere σ and its positive weight. -/
public theorem manuscript_actual_indicator_variation_defect_measurable_nonneg
    {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0 : E) 1
    let b := μ.real B
    let S := sphere (0 : E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ : E) y) '' X)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ : E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1 : ℂ))) (t • (e : E))
    let κ := b * ((2 * Real.pi)^(d+1))⁻¹
    let A := fun θ : S => κ * ∫ ξ : E, ‖ψ θ ‖ξ‖ - Φ ‖ξ‖‖^2 ∂μ
    Measurable A ∧ ∀ θ, 0 ≤ A θ := by
  intro E μ B b S e h Θ ψ Φ κ A
  let J := fun p : S × E => ψ p.1 ‖p.2‖
  let G := fun p : S × E => Φ ‖p.2‖
  have hJM : Measurable J :=
    (manuscript_actual_indicator_profile_energies_for_defect X hX hHalf hTop).2.2.2.1
  let D0 := B.indicator (fun _ : E => (1 : ℂ))
  have hBtop : μ B ≠ ∞ := (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hD0 : Integrable D0 := memLp_one_iff_integrable.1
    (memLp_indicator_const 1 measurableSet_closedBall.nullMeasurableSet _ (.inr hBtop))
  have hΦC : Continuous Φ :=
    (continuous_const : Continuous (fun _ : ℝ => Complex.ofReal b⁻¹)).mul
      ((compareShapeVariation_literalFourier_continuous_bounded D0 hD0).1.comp
        ((continuous_id : Continuous (id : ℝ → ℝ)).smul
          (continuous_const : Continuous (fun _ : ℝ => (e : E)))))
  have hGC : Continuous G := hΦC.comp (continuous_norm.comp continuous_snd)
  let Z := fun p : S × E => J p - G p
  have hZM : Measurable Z := hJM.sub hGC.measurable
  have hAM : Measurable A :=
    measurable_const.mul (hZM.norm.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hκ : 0 ≤ κ := mul_nonneg ENNReal.toReal_nonneg
    (inv_nonneg.mpr (pow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _))
  exact ⟨hAM,fun θ => mul_nonneg hκ (integral_nonneg fun _ => sq_nonneg _)⟩

end TuranConvex
