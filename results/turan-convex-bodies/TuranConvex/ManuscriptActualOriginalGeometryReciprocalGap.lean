module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualOriginalGeometryTwoVolumeExpansions
import TuranConvex.ManuscriptActualHaarSphereGeometricMomentBounds
import TuranConvex.ManuscriptActualGeometryReciprocalMomentComparison

open MeasureTheory Set Metric
open scoped ENNReal

namespace TuranConvex

/-- Actual same-body reciprocal volume minus weighted angular mass,
with the geometric coefficient of TeX 1009 and a quantitative
small-deformation remainder. Pointwise radial and inverse-support
errors are those of the original physical and Taylor producers. -/
public theorem manuscript_actual_original_geometry_reciprocal_gap
    {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin (d+1))))
    (hK : IsCompact K) (hc : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hInterior : (interior K).Nonempty)
    (g : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → EuclideanSpace ℝ (Fin (d+1)))
    (B M t e : ℝ) (hg : Measurable g) (hgb : ∀ θ, ‖g θ‖ ≤ M*t) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let b := μ.real (closedBall (0:E) 1)
    let D : ℝ := (d+1:ℕ)
    let H := fun y : E => sSup ((fun z : E => inner ℝ z y) '' K)
    let U : sphere (0:E) 1 → ℝ := fun θ => H (θ:E)-1
    let ell := D*B
    let q := D*(D-1)/2*B^2+D/2*M^2
    Measurable U → (∀ θ, |U θ| ≤ B*t) →
    ell*t+(q+e)*t^2 ≤ 1/2 →
    (∀ θ : sphere (0:E) 1, ∃ ρ : ℝ,
      (∀ r : ℝ, 0 ≤ r → (r • (θ:E) ∈ K ↔ r ≤ ρ)) ∧
        |ρ^(d+1)-(1+D*U θ+(D*(D-1)/2)*(U θ)^2-(D/2)*‖g θ‖^2)| ≤ e*t^2) →
    (∀ θ : sphere (0:E) 1,
      |((H (θ:E))^(d+1))⁻¹-(1-D*U θ+(D*(D+1)/2)*(U θ)^2)| ≤ e*t^2) →
    |b / μ.real K - (∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ) -
      (D/2*(∫ θ,‖g θ‖^2 ∂σ)-D^2*((∫ θ,(U θ)^2 ∂σ)-(∫ θ,U θ ∂σ)^2))| ≤
      2*e*t^2+2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2)) := by
  intro E μ σ b D H U ell q hU hUb hsmall hBody hPolar
  let P : Set E := {y | H y ≤ 1}
  let X := μ.real K/b
  let Y := μ.real P/b
  let m := ∫ θ,U θ ∂σ
  let u := ∫ θ,(U θ)^2 ∂σ
  let v := ∫ θ,‖g θ‖^2 ∂σ
  have hD : (1:ℝ) ≤ D := by
    change (1:ℝ) ≤ (↑(d+1):ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
  obtain ⟨hX,hY,hYint⟩ := manuscript_actual_original_geometry_two_volume_expansions
    K hK hc hSym hInterior g (B*t) (M*t) (e*t^2) hg hgb hU hUb hBody hPolar
  obtain ⟨hm,hu0,hu,hv0,hv⟩ :=
    manuscript_actual_haar_sphere_geometric_moment_bounds U g B M t hU hg hUb hgb
  have h := manuscript_actual_geometry_reciprocal_moment_comparison
    D m u v B M t e X Y hD hm hu0 hu hv0 hv hX hY hsmall
  have hXinv : X⁻¹ = b/μ.real K := by
    change (μ.real K/b)⁻¹ = _
    rw [inv_div]
  have hY' : Y = ∫ θ : sphere (0:E) 1, ((H (θ:E))^(d+1))⁻¹ ∂σ := hYint
  change |X⁻¹-Y-(D/2*v-D^2*(u-m^2))| ≤
    2*e*t^2+2*((q+e)*t^2*(2*ell*t+(q+e)*t^2)+(ell*t)^2*(ell*t+(q+e)*t^2)) at h
  rw [hXinv,hY'] at h
  exact h

end TuranConvex
