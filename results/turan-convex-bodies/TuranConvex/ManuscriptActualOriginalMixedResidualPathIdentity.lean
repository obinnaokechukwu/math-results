module
public import TuranConvex.ManuscriptActualOriginalMixedSpectralResidualIdentity
public import Mathlib.Analysis.InnerProductSpace.Continuous
import TuranConvex.ManuscriptActualOriginalSupportPathRelativeWeight

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate BigOperators
namespace TuranConvex

/-- The exact literal mixed spectral residual identity on the actual
original support path, with a common punctured neighborhood derived from
true geometry. No limit or numerical asymptotic algebra enters this
boundary wrapper. -/
public theorem manuscript_actual_original_mixed_residual_path_identity
    (d r : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ=>q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let h := fun (s : ℝ) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' K s)
    let μ : Measure E := volume
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let B₀ := closedBall (0:E) 1
    let b := μ.real B₀
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let Θ := fun s => compareShapeVariation_manuscriptLiteralFourier
      ((K s).indicator (fun _ : E => (↑((μ.real (K s))⁻¹) : ℂ)))
    let ψ := fun (s : ℝ) (θ : S) (t : ℝ) => Θ s ((t/h s θ) • (θ:E))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B₀.indicator (fun _ => (1:ℂ))) (t • (e:E))
    let P := fun (θ:S) (t:ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let C := fun s => ∫ θ:S, κ*(∫ ξ:E,
      ((ψ s θ ‖ξ‖-Φ ‖ξ‖)*conj (P θ ‖ξ‖)).re ∂μ) ∂σ
    let A := fun s => ∫ θ:S, κ*(∫ ξ:E, ‖ψ s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ∂σ
    let J := ∫ θ:S, κ*(∫ ξ:E, ‖P θ ‖ξ‖‖^2 ∂μ) ∂σ
    let U := fun s => ∫ θ:S, κ*(∫ ξ:E,
      ‖ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2 ∂μ) ∂σ
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    ContinuousOn F₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    ∃ δ>0,∀ s:ℝ,s≠0→|s|<δ→U s=A s-2*s*C s+s^2*J := by
  intro E S h μ σ B₀ b e Θ ψ Φ P κ C A J U hK hFc hv hSupport
  obtain ⟨M,_,δW,hδW,hW⟩ := manuscript_actual_original_support_path_relative_weight
    K F F₀ hK hFc hv hSupport
  refine ⟨δW,hδW,?_⟩
  intro s hs hsmall
  obtain ⟨hc,hsym,hHalf,hTop,_,_,hRel,hRelSmall⟩ := hW s hs hsmall
  obtain ⟨_,hcv,_,hi⟩ := hK s hs
  have hClose (θ:S) : |((h s θ)^(d+1))⁻¹-1|≤M* |s| := by
    simpa only [finrank_euclideanSpace_fin] using hRel θ
  exact (manuscript_actual_original_mixed_spectral_residual_identity r (K s)
    hc hcv hsym hi hHalf hTop (M* |s|) hRelSmall q hq s hClose).2.2.2.2

end TuranConvex
