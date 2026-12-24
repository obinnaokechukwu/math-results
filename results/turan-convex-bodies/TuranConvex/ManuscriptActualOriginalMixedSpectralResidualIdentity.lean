module
public import TuranConvex.LiteralFourierManuscriptBallPolynomial
public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TuranConvex.ManuscriptActualIndicatorDefectProductSquareIntegrable
import TuranConvex.ManuscriptActualContinuousRadialPolynomialProfileProductSquareIntegrable
import TuranConvex.ActualNestedScaledComplexResidual

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate
namespace TuranConvex

/-- The exact unweighted mixed spectral defect of the original K and
literal finite radial coefficient family expands as the two true
squared norms minus twice the genuine signed cross. All angular
integrability is proved. -/
public theorem manuscript_actual_original_mixed_spectral_residual_identity
    {d : ℕ} (r : ℕ) (X : Set (EuclideanSpace ℝ (Fin (d+1)))) (hX : IsCompact X)
    (hc : Convex ℝ X) (hSym : ∀ x ∈ X, -x ∈ X) (hInterior : (interior X).Nonempty)
    (hHalf : closedBall (0 : EuclideanSpace ℝ (Fin (d+1))) (1/2) ⊆ X)
    (hTop : X ⊆ closedBall 0 2) (δ : ℝ) (hδ : δ ≤ 1/2)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ => q θ j)) (s : ℝ) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let ν := μ.toSphere
    let σ := (ν univ)⁻¹ • ν
    let S := sphere (0:E) 1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun θ : S => sSup ((fun y => inner ℝ (θ:E) y) '' X)
    let Θ := compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let ψ := fun (θ : S) (t : ℝ) => Θ ((t/h θ) • (θ:E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B.indicator (fun _ => (1:ℂ))) (t • (e:E))
    let P := fun (θ:S) (t:ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let A := fun θ:S => κ*∫ ξ:E, ‖ψ θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ
    let J := fun θ:S => κ*∫ ξ:E, ‖P θ ‖ξ‖‖^2 ∂μ
    let C := fun θ:S => κ*∫ ξ:E, ((ψ θ ‖ξ‖-Φ ‖ξ‖)*conj (P θ ‖ξ‖)).re ∂μ
    let U := fun θ:S => κ*∫ ξ:E, ‖ψ θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2 ∂μ
    (∀ θ:S, |((h θ)^(d+1))⁻¹-1| ≤ δ) →
      Integrable A σ ∧ Integrable J σ ∧ Integrable C σ ∧ Integrable U σ ∧
        (∫ θ,U θ ∂σ) = (∫ θ,A θ ∂σ)-2*s*(∫ θ,C θ ∂σ)+s^2*(∫ θ,J θ ∂σ) := by
  intro E μ B b ν σ S e h Θ ψ Φ P κ A J C U hClose
  let f (p:S×E) := ψ p.1 ‖p.2‖-Φ ‖p.2‖
  let g (p:S×E) := P p.1 ‖p.2‖
  obtain ⟨hfM,hf⟩ := manuscript_actual_indicator_defect_product_square_integrable
    X hX hc hSym hInterior hHalf hTop δ hδ hClose
  obtain ⟨hgM,hg⟩ := manuscript_actual_continuous_radial_polynomial_profile_product_square_integrable r q hq
  have hν0 : ν univ ≠ 0 := by
    rw [ne_eq,Measure.measure_univ_eq_zero]
    exact μ.toSphere_ne_zero
  have : IsProbabilityMeasure σ := ⟨by
    change ((ν univ)⁻¹ • ν) univ = 1
    rw [smul_apply,smul_eq_mul,mul_comm,ENNReal.mul_inv_cancel hν0 (measure_ne_top ν univ)]⟩
  exact actual_nested_scaled_complex_residual σ μ f g hfM.aestronglyMeasurable
    hgM.aestronglyMeasurable hf hg κ s

end TuranConvex
