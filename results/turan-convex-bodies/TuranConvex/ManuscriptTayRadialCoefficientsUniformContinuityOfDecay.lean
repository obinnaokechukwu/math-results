module

public import TuranConvex.ManuscriptTayRadialCoefficientDifferenceProfileDistance
public import TuranConvex.ManuscriptTayProfileStrongContinuityOfDecay
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Metric Set
open scoped Topology

namespace TuranConvex

/-- Once the actual Claim 3 finite radial representation of
a profile family is known, its coefficient functions are
uniformly continuous on the compact parameter space.
No measurable or continuous choice of representatives is an
input. Claim 2's genuine decay and pointwise continuity give
strong-H continuity, and physical Parseval gives an inverse
coordinate bound for any two selected radial polynomials. -/
public theorem manuscript_tay_radial_coefficients_uniform_continuity_of_decay
    {Θ : Type*} [PseudoMetricSpace Θ] [CompactSpace Θ]
    (d r : ℕ) (e : sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)
    (C : ℝ) (F : Θ → ℝ → ℂ) (q : Θ → Fin (r+1) → ℝ)
    (hM : ∀ θ, Measurable (F θ))
    (hCont : ∀ t, Continuous (fun θ => F θ t))
    (hDecay : ∀ θ (t : ℝ), 0≤t →
      ‖F θ t‖≤C*Real.sqrt (((1+t)^(d+2))⁻¹)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let _κ := b*((2*Real.pi)^(d+1))⁻¹
    let P := fun (a : Fin (r+1)→ℝ) (t : ℝ) =>
      Complex.ofReal b⁻¹*compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r a) (t • (e:E))
    (∀ (θ : Θ) (t : ℝ), F θ t=P (q θ) t) →
      ∀ j, UniformContinuous (fun θ => q θ j) := by
  intro E μ B b κ P hRep j
  obtain ⟨D,hD,hInv⟩ := manuscript_tay_radial_coefficient_difference_le_profile_distance d r e
  have hStrong (θ₀ : Θ) :
      Tendsto (fun θ => Real.sqrt (κ*∫ ξ : E,‖P (q θ) ‖ξ‖-P (q θ₀) ‖ξ‖‖^2 ∂μ))
        (𝓝 θ₀) (𝓝 0) := by
    have H := manuscript_tay_profile_strong_continuity_of_decay d κ C F
      hM hCont hDecay θ₀
    simp_rw [hRep] at H
    exact H
  apply CompactSpace.uniformContinuous_of_continuous
  apply continuous_iff_continuousAt.mpr
  intro θ₀
  change Tendsto (fun θ => q θ j) (𝓝 θ₀) (𝓝 (q θ₀ j))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hNear := (Metric.tendsto_nhds.mp (hStrong θ₀)) (ε/D) (div_pos hε hD)
  filter_upwards [hNear] with θ hθ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)] at hθ
  rw [Real.dist_eq]
  exact (hInv (q θ) (q θ₀) j).trans_lt
    ((mul_lt_mul_of_pos_left hθ hD).trans_eq (by field_simp [hD.ne']))

end TuranConvex
