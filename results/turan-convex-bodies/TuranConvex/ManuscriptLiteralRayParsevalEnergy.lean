module
public import TuranConvex.ManuscriptActualBallDiscrepancyRadialParsevalEnergy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptRadialWeightedEnergyTransfer

open MeasureTheory Set Metric

namespace TuranConvex

public theorem manuscript_literal_ray_parseval_energy
    {n : ℕ} (D : EuclideanSpace ℝ (Fin (n+1)) → ℂ)
    (hD₁ : Integrable D) (hD₂ : MemLp D 2 volume)
    (u R : ℝ → ℂ)
    (hDF : ∀ ξ, compareShapeVariation_manuscriptLiteralFourier D ξ =
      (↑((volume : Measure (EuclideanSpace ℝ (Fin (n+1)))).real
        (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) : ℂ) * u ‖ξ‖)
    (hR : Integrable (fun t : ℝ => |t|^n * ‖R t‖))
    (hbound : ∀ t : ℝ, ‖u t‖^2 ≤ ‖R t‖) :
    let E := EuclideanSpace ℝ (Fin (n+1))
    let μ : Measure E := volume
    let b := μ.real (closedBall (0 : E) 1)
    let κ := ((2*Real.pi)^(n+1))⁻¹
    let ν := (b*κ) * (((↑(n+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^n * ‖R t‖)
    (∫ x, ‖D x‖^2) ≤ b*ν := by
  intro E μ b κ ν
  have hdim : Module.finrank ℝ E = n+1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n+1)
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  obtain ⟨hRambient,hRmeasure⟩ :=
    manuscript_radial_weighted_energy_transfer μ n hdim (fun t => ‖R t‖) hR
  have H := (manuscript_actual_ball_discrepancy_radial_parseval_and_energy
    D hD₁ hD₂ b hb u (fun t => ‖R t‖) hDF hRambient hbound).2
  change (∫ x, ‖D x‖^2) ≤
    b * ((b*κ) * (∫ x : E, ‖R ‖x‖‖ ∂μ)) at H
  change (∫ x : E, ‖R ‖x‖‖ ∂μ) =
    ((↑(n+1) : ℝ)*b) * ∫ t in Ioi (0 : ℝ), t^n * ‖R t‖ at hRmeasure
  rw [hRmeasure] at H
  exact H

end TuranConvex
