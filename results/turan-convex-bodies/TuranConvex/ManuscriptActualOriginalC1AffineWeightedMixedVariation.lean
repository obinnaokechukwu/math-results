module
public import TuranConvex.ManuscriptActualOriginalC1MixedResidualVariation
public import TuranConvex.ManuscriptActualOriginalPolynomialProfileWeightedPath
import TuranConvex.ManuscriptActualAffineRadialProfileTauBound
import TuranConvex.ManuscriptLiteralRadialProfileUnitAddScaled
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate BigOperators
namespace TuranConvex

/-- Exact true weighted affine mixed variation on the original intrinsic
C¹ path for arbitrary continuous finite q. The actual affine profile
and actual measure transfer are proved, not replaced by an unweighted
or conditional spectral surrogate. -/
public theorem manuscript_actual_original_C1_affine_weighted_mixed_variation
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
    let _Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier (B₀.indicator (fun _ => (1:ℂ))) (t • (e:E))
    let P := fun (θ:S) (t:ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t • (e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let J := ∫ θ:S, κ*(∫ ξ:E, ‖P θ ‖ξ‖‖^2 ∂μ) ∂σ
    let a := fun (s:ℝ) (θ:S) (j:Fin (r+1)) => (if j=0 then 1 else 0)+s*q θ j
    let Paff := fun (s:ℝ) (θ:S) (t:ℝ) => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (a s θ)) (t • (e:E))
    let ω := fun s:ℝ => σ.withDensity (fun θ => ↑(Real.toNNReal (((h s θ)^(d+1))⁻¹)))
    let Aaff := fun (s:ℝ) (θ:S) => κ*∫ ξ:E, ‖Paff s θ ‖ξ‖-ψ s θ ‖ξ‖‖^2 ∂μ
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
      Integrable (Aaff s) (ω s) ∧
      |(∫ θ:S,Aaff s θ ∂ω s)-s^2*(Q₀-2*manuscript_actual_mixed_moment_functional d r q g+J)|≤ε*s^2 := by
  intro E S h g μ σ B₀ b e Θ ψ Φ P κ J a Paff ω Aaff D Q₀ hK htan hF hFc hGc hv hg hSupport hGcont
  let Q := Q₀-2*manuscript_actual_mixed_moment_functional d r q g+J
  let U := fun s => ∫ θ:S, κ*(∫ ξ:E,
    ‖ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2 ∂μ) ∂σ
  have hU := manuscript_actual_original_C1_mixed_residual_variation
    d r K F F₀ G G₀ q hq hK htan hF hFc hGc hv hg hSupport hGcont
  have hEq (s:ℝ) : (∫ θ:S,Aaff s θ ∂σ)=U s := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun θ=>?_)
    change κ*(∫ ξ:E,‖Paff s θ ‖ξ‖-ψ s θ ‖ξ‖‖^2 ∂μ)=
      κ*(∫ ξ:E,‖ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2 ∂μ)
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun ξ=>?_)
    have hAffine : Paff s θ ‖ξ‖=Φ ‖ξ‖+(s:ℂ)*P θ ‖ξ‖ :=
      manuscript_literal_radial_profile_unit_add_scaled (d+1) r (q θ) s (e:E) ‖ξ‖
    change ‖Paff s θ ‖ξ‖-ψ s θ ‖ξ‖‖^2 =
      ‖ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖‖^2
    rw [hAffine]
    have he : Φ ‖ξ‖+(s:ℂ)*P θ ‖ξ‖-ψ s θ ‖ξ‖ =
        -(ψ s θ ‖ξ‖-Φ ‖ξ‖-(s:ℂ)*P θ ‖ξ‖) := by ring
    rw [he,norm_neg]
  have hU' : ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ→
      |(∫ θ:S,Aaff s θ ∂σ)-s^2*Q|≤ε*s^2 := by
    intro ε hε
    obtain ⟨δ,hδ,hM⟩ := hU ε hε
    refine ⟨δ,hδ,?_⟩
    intro s hs hsmall
    rw [hEq]
    exact hM s hs hsmall
  obtain ⟨C,hC,hTau⟩ := manuscript_actual_affine_radial_profile_tau_bound r q hq
  let τ := fun s:ℝ=>C* |s|
  have hData : ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ →
      (∀ j, Measurable (fun θ=>a s θ j)) ∧ 0≤τ s ∧
      ∀ θ, Real.sqrt (κ*∫ ξ:E,‖Paff s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ)≤τ s := by
    refine ⟨1,zero_lt_one,?_⟩
    intro s _ _
    exact ⟨(hTau s).1,mul_nonneg hC (abs_nonneg s),(hTau s).2⟩
  exact manuscript_actual_original_polynomial_profile_weighted_path r K F F₀ a τ Q
    hK hFc hv hSupport hData hU'

end TuranConvex
