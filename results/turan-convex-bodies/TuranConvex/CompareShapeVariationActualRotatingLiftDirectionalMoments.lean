module
public import TuranConvex.CompareShapeVariationManuscriptEuclideanVolumeIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TuranConvex.CompareShapeVariationUnitSphereIsometryTransitive

public section
open MeasureTheory Set Metric Filter

namespace TuranConvex

/-- The actual almost-everywhere rotation law of a compact Fourier lift is
enough for its real directional moments to agree at every unit axis. -/
theorem compareShapeVariation_actualRotatingLift_directionalEvenMoment_constant
    (d : ℕ) (U : EuclideanSpace ℝ (Fin d) → ℂ) (hU : Integrable U)
    (hRot : ∀ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (U ∘ L) =ᵐ[volume] U)
    (v w : sphere (0:EuclideanSpace ℝ (Fin d)) 1) (j : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x (v:EuclideanSpace ℝ (Fin d)))^(2*j) * (U x).re) =
      ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x (w:EuclideanSpace ℝ (Fin d)))^(2*j) * (U x).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume
  let F := fun (z : sphere (0:E) 1) (x : E) => (inner ℝ x (z:E))^(2*j) * (U x).re
  change (∫ x, F v x ∂μ) = ∫ x, F w x ∂μ
  obtain ⟨Q,hQ⟩ := compareShapeVariation_unitSphere_isometryTransitive v w
  have hMp : MeasurePreserving Q μ μ :=
    compareShapeVariation_manuscriptEuclideanVolume_isometry d Q
  have hCont : Continuous (fun x : E => (inner ℝ x (w:E))^(2*j)) :=
    (continuous_id.inner continuous_const).pow _
  have hFm : AEStronglyMeasurable (F w) μ :=
    hCont.aestronglyMeasurable.mul hU.re.aestronglyMeasurable
  have hMap : Measure.map Q μ = μ := hMp.map_eq
  have hFm' : AEStronglyMeasurable (F w) (Measure.map Q μ) := by
    rw [hMap]
    exact hFm
  have hh := integral_map hMp.measurable.aemeasurable hFm'
  rw [hMap] at hh
  have hAE : (fun x => F w (Q x)) =ᵐ[μ] F v := by
    filter_upwards [hRot Q] with x hx
    change U (Q x)=U x at hx
    change (inner ℝ (Q x) (w:E))^(2*j)*(U (Q x)).re =
      (inner ℝ x (v:E))^(2*j)*(U x).re
    rw [hx,← hQ,Q.inner_map_map]
  exact (integral_congr_ae hAE).symm.trans hh.symm

end TuranConvex
