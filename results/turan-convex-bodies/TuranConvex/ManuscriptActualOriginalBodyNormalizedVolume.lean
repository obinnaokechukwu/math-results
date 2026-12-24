module
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalBodyGaugeRadialProfile
import TuranConvex.ManuscriptActualBodyRadialVolumeWeightedPolar

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Literal volume and radial profile of the original K. The unit-sphere
probability is precisely normalized Haar.toSphere; no R or cone identity
is supplied by the caller. Any radius obtained in the physical power
expansion equals the gauge radius of this same body. -/
public theorem manuscript_actual_original_body_normalized_volume
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let R : sphere (0:E) 1 → ℝ := fun θ => (gauge K (θ:E))⁻¹
    σ univ = 1 ∧ 0 < b ∧ μ K ≠ ∞ ∧
      μ.real K / b = ∫ θ, (R θ)^(d+1) ∂σ ∧
      (∀ θ : sphere (0:E) 1, 0 < R θ) ∧ Continuous R ∧
      (∀ (θ : sphere (0:E) 1) (r : ℝ), 0 ≤ r →
        (r • (θ:E) ∈ K ↔ r ≤ R θ)) ∧
      (∀ (θ : sphere (0:E) 1) (ρ : ℝ),
        (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K ↔ r ≤ ρ)) → ρ = R θ) := by
  intro E μ σ b R
  obtain ⟨h0,hRC,hR,hRay,hUnique⟩ :=
    manuscript_actual_original_body_gauge_radial_profile K hK hc hSym hInterior
  have hV := manuscript_actual_body_radial_volume_weighted_polar K hK h0 R hRC hR
    (fun θ r hr => hRay θ r hr.le)
  exact ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2,hR,hRC,hRay,hUnique⟩

end TuranConvex
