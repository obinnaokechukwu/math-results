module
public import TuranConvex.ManuscriptActualOriginalC1MixedCrossSlope
public import TuranConvex.ManuscriptActualOriginalC1IndicatorEnergyVariation
import TuranConvex.ManuscriptActualOriginalMixedResidualPathIdentity
import TuranConvex.MixedResidualSecondOrderCutoff

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate BigOperators
namespace TuranConvex

/-- Exact actual unweighted affine mixed spectral residual variation for
any genuine finite continuous coefficient family q. The limiting square
coefficient is the actual p=0 geometry, literal finite moment cross, and
actual Fourier polynomial norm. The result does not assume strong-H
Taylor or a realized first derivative. -/
public theorem manuscript_actual_original_C1_mixed_residual_variation
    (d r : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1 → Fin (r+1) → ℝ)
    (hq : ∀ j, Continuous (fun θ=>q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let h := fun (s : ℝ) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' K s)
    let g := fun θ : S => F₀ θ.val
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
    let _C := fun s => ∫ θ:S, κ*(∫ ξ:E,
      ((ψ s θ ‖ξ‖-Φ ‖ξ‖)*conj (P θ ‖ξ‖)).re ∂μ) ∂σ
    let _A := fun s => ∫ θ:S, κ*(∫ ξ:E, ‖ψ s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ∂σ
    let J := ∫ θ:S, κ*(∫ ξ:E, ‖P θ ‖ξ‖‖^2 ∂μ) ∂σ
    let U := fun s => ∫ θ:S, κ*(∫ ξ:E,
      ‖ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2 ∂μ) ∂σ
    let D : ℝ := d+1
    let Q₀ := D/2*(∫ θ:S, ‖G₀ θ.val‖^2 ∂σ) -
      D^2*((∫ θ:S,(F₀ θ.val)^2 ∂σ)-(∫ θ:S,F₀ θ.val ∂σ)^2)
    (∀ s : ℝ, s ≠ 0 → IsCompact (K s) ∧ Convex ℝ (K s) ∧
      (∀ z ∈ K s, -z ∈ K s) ∧ (interior (K s)).Nonempty) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → inner ℝ (G s x) x = 0) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 → HasFDerivAt
      (fun v : LinearMap.ker ((innerSL ℝ x).toLinearMap) =>
        F s ((v : E) + Real.sqrt (1-‖(v : E)‖^2) • x))
      ((innerSL ℝ (G s x)).comp (LinearMap.ker ((innerSL ℝ x).toLinearMap)).subtypeL) 0) →
    ContinuousOn F₀ S → ContinuousOn G₀ S →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, |F s x-F₀ x| < ε) →
    (∀ ε > 0, ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      ∀ x ∈ S, ‖G s x-G₀ x‖ < ε) →
    (∀ s : ℝ, s ≠ 0 → ∀ x : E, ‖x‖ = 1 →
      sSup ((fun z : E => inner ℝ z x) '' K s) = 1+s*F s x) →
    (∀ s : ℝ, s ≠ 0 → ContinuousOn (G s) S) →
    ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ →
      |U s-s^2*(Q₀-2*manuscript_actual_mixed_moment_functional d r q g+J)|≤ε*s^2 := by
  intro E S h g μ σ B₀ b e Θ ψ Φ P κ C A J U D Q₀ hK htan hF hFc hGc hv hg hSupport hGcont
  let L := manuscript_actual_mixed_moment_functional d r q g
  have hA := manuscript_actual_original_C1_indicator_energy_variation
    K F F₀ G G₀ hK htan hF hFc hGc hv hg hSupport hGcont
  have hC := manuscript_actual_original_C1_mixed_cross_slope
    d r K F F₀ G G₀ q hq hK htan hF hFc hGc hv hg hSupport
  have hEq := manuscript_actual_original_mixed_residual_path_identity d r K F F₀ q hq hK hFc hv hSupport
  have hAmod : ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→|A s-s^2*Q₀|≤ε*s^2 := by
    intro ε hε
    obtain ⟨δ,hδ,hVar⟩ := hA ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hsmall
    have hh := (hVar s hs hsmall).2
    change |A s-s^2*(((d+1:ℕ):ℝ)/2*(∫ θ:S,‖G₀ θ.val‖^2 ∂σ)-
      (((d+1:ℕ):ℝ)^2)*((∫ θ:S,(F₀ θ.val)^2 ∂σ)-(∫ θ:S,F₀ θ.val ∂σ)^2))|≤ε*s^2 at hh
    simpa only [Nat.cast_add,Nat.cast_one,Q₀,D] using hh
  exact mixed_residual_second_order_cutoff A C U Q₀ L J hEq hAmod hC

end TuranConvex
