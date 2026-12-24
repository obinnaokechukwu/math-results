module
public import TuranConvex.ManuscriptActualVariationPolynomialAngularCrossSlope
public import TuranConvex.ManuscriptActualMixedMomentFunctionalUniformLipschitz
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TuranConvex.ManuscriptActualOriginalC1CrossPathFields
import TuranConvex.ManuscriptContinuousFiniteCoefficientsUniformSum

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal ComplexConjugate BigOperators
namespace TuranConvex

/-- True original C¹ body path mixed spectral cross quotient converges
to the literal finite moment functional on its actual limiting support
field. This consumes genuine radial/gauge and support field data, not
a supplied weak limit or an assumed first coefficient realization. -/
public theorem manuscript_actual_original_C1_mixed_cross_slope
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
    let C := fun s => ∫ θ:S, κ*(∫ ξ:E,
      ((ψ s θ ‖ξ‖-Φ ‖ξ‖)*conj (P θ ‖ξ‖)).re ∂μ) ∂σ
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
    ∀ ε>0, ∃ δ>0, ∀ s:ℝ,s≠0→|s|<δ →
      |C s/s-manuscript_actual_mixed_moment_functional d r q g|≤ε := by
  intro E S h g μ σ B₀ b e Θ ψ Φ P κ C hK htan hF hFc hGc hv hg hSupport
  have hgc : Continuous g := hFc.domRestrict
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0:E) 1)
  obtain ⟨Q,hQ,hQB⟩ := manuscript_continuous_finite_coefficients_uniform_sum q hq
  have hqB (θ:S) (j:Fin (r+1)) : |q θ j|≤Q :=
    (Finset.single_le_sum (fun k _=>abs_nonneg (q θ k)) (Finset.mem_univ j)).trans (hQB θ)
  let R := fun (s:ℝ) (θ:S) => (gauge (K s) (θ:E))⁻¹
  let Fᵣ := fun (s:ℝ) (θ:S) => (R s θ-1)/s
  let Fₕ := fun (s:ℝ) (θ:S) => F s θ.val
  obtain ⟨B,αᵣ,αₕ,hB,hαᵣ,hαₕ,hPath⟩ :=
    manuscript_actual_original_C1_cross_path_fields d K F F₀ G G₀
      hK htan hF hFc hGc hv hg hSupport
  have hs₀ : Tendsto (fun s:ℝ=>s) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsne : ∀ᶠ s:ℝ in (𝓝[≠] (0:ℝ)),s≠0 := self_mem_nhdsWithin
  have hLim := manuscript_actual_variation_polynomial_angular_cross_slope d r
    (𝓝[≠] (0:ℝ)) hs₀ hsne K Fᵣ Fₕ g hgc B hB αᵣ αₕ hαᵣ hαₕ
      hPath q (fun j=>(hq j).measurable) Q hQ hqB
  change Tendsto (fun s=>C s/s) (𝓝[≠] (0:ℝ))
    (𝓝 (manuscript_actual_mixed_moment_functional d r q g)) at hLim
  intro ε hε
  obtain ⟨δ,hδ,hNear⟩ := Metric.tendsto_nhdsWithin_nhds.mp hLim ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs hsmall
  have hdist : dist s 0<δ := by simpa only [Real.dist_eq,sub_zero] using hsmall
  have hh := hNear hs hdist
  rw [Real.dist_eq] at hh
  exact hh.le

end TuranConvex
