module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalBodyVolumeExpansion
import TuranConvex.ManuscriptActualOriginalPolarVolumeExpansion
import TuranConvex.ManuscriptActualOriginalPolarVolumeAndWeightMass

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- The two simultaneous volume expansions for one actual K and its
literal polar, with identical H, U and Haar probability σ. The angular
weight mass is exactly the same Y as the polar volume, not an
independent scalar supplied to the cancellation. -/
public theorem manuscript_actual_original_geometry_two_volume_expansions
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M ε : ℝ) (hg : Measurable g) (hgb : ∀ θ, ‖g θ‖ ≤ M) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let D : ℝ := (d+1:ℕ)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let U : sphere (0:E) 1 → ℝ := fun θ => H (θ:E)-1
    let P : Set E := {y | H y ≤ 1}
    let X := μ.real K/b
    let Y := μ.real P/b
    Measurable U → (∀ θ, |U θ| ≤ B) →
    (∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
      (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K ↔ r ≤ ρ)) ∧
        |ρ^(d+1)-(1+D*U θ+(D*(D-1)/2)*(U θ)^2-(D/2)*‖g θ‖^2)| ≤ ε) →
    (∀ θ : sphere (0:E) 1,
      |((H (θ:E))^(d+1))⁻¹-(1-D*U θ+(D*(D+1)/2)*(U θ)^2)| ≤ ε) →
    |X-(1+D*(∫ θ,U θ ∂σ)+(D*(D-1)/2)*(∫ θ,(U θ)^2 ∂σ)
        -(D/2)*(∫ θ,‖g θ‖^2 ∂σ))| ≤ ε ∧
    |Y-(1-D*(∫ θ,U θ ∂σ)+(D*(D+1)/2)*(∫ θ,(U θ)^2 ∂σ))| ≤ ε ∧
    Y = ∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ := by
  intro E μ σ b D H U P X Y hU hUb hBody hPolar
  have hX := manuscript_actual_original_body_volume_expansion K hK hc hSym hInterior
    U g B M ε hU hg hUb hgb hBody
  have hY := manuscript_actual_original_polar_volume_expansion K hK hc hSym hInterior
    B ε hU hUb hPolar
  have hMass := manuscript_actual_original_polar_volume_and_weight_mass K hK hc hSym hInterior
  exact ⟨hX,hY,hMass.2.2.2.1⟩

end TuranConvex
