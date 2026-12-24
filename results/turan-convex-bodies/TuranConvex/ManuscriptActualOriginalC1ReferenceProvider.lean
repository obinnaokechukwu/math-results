module
public import TuranConvex.ManuscriptActualOriginalReferenceComparisonGeometry
public import TuranConvex.ManuscriptActualAffineRadialProfileTauBound
public import TuranConvex.ManuscriptActualPolynomialReferenceEtaFromGeometricQ
public import TuranConvex.ManuscriptActualOriginalC1WeightedResidualGeometricCentre
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal BigOperators

namespace TuranConvex

/-- Assemble all original comparison reference data from a single
literal finite spectral centre. Once its geometric norm and mixed
pairing are identified, the actual affine profile satisfies the
original geometry, tau, eta=o(|s|), and weighted Q(g−p) rates. -/
public theorem manuscript_actual_original_C1_reference_provider
    {d : ℕ} (r : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (p : MvPolynomial (Fin (d+1)) ℝ)
    (hpEven : ∀ z:Fin (d+1)→ℝ,MvPolynomial.eval (fun i=>-z i) p=MvPolynomial.eval z p)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (hq : ∀ j,Continuous (fun θ=>q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let _D : ℝ := (d+1:ℕ)
    let e₀ : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0, by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let h := fun (X : Set E) (θ : S) => sSup ((fun y => inner ℝ (θ:E) y) '' X)
    let ω := fun X : Set E => σ.withDensity (fun θ => ↑(Real.toNNReal (((h X θ)^(d+1))⁻¹)))
    let Θ := fun X : Set E => compareShapeVariation_manuscriptLiteralFourier
      (X.indicator (fun _ : E => (↑((μ.real X)⁻¹) : ℂ)))
    let Φ := fun t : ℝ => Complex.ofReal b⁻¹ *
      compareShapeVariation_manuscriptLiteralFourier
        ((closedBall (0:E) 1).indicator (fun _ => (1 : ℂ))) (t • (e₀:E))
    let fp := fun θ:S=>MvPolynomial.eval θ.val.ofLp p
    let gp := fun θ:S=>compareShapeVariation_polynomialTangentGradient (d+1) p θ.val
    let f := fun θ:S=>F₀ θ.val
    let g := fun θ:S=>G₀ θ.val
    let P₁ := fun (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t•(e₀:E))
    let J := ∫ θ:S,(b*κ)*(∫ ξ:E,‖P₁ θ ‖ξ‖‖^2 ∂μ) ∂σ
    let Qp := manuscript_actual_C1_geometric_Q d fp gp
    let Q := manuscript_actual_C1_geometric_Q d (fun θ=>f θ-fp θ) (fun θ=>g θ-gp θ)
    J=Qp →
    manuscript_actual_mixed_moment_functional d r q fp=Qp →
    manuscript_actual_mixed_moment_functional d r q f=
      manuscript_actual_C1_geometric_B d f fp g gp →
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
    ∃ (τ δ : ℝ → ℝ) (Cτ Cδ : ℝ),
      0 ≤ Cτ ∧ 0 ≤ Cδ ∧
      let aff := fun (s:ℝ) (θ:S) (j:Fin (r+1))=>(if j=0 then 1 else 0)+s*q θ j
      let L := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ 1+s*MvPolynomial.eval θ.val.ofLp p}
      let P := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (aff s θ)) (t • (e₀:E))
      let A := fun (s : ℝ) (X : Set E) (θ : S) => (b*κ) * ∫ ξ : E,
        ‖P s θ ‖ξ‖-Θ X ((‖ξ‖ / h X θ) • (θ:E))‖^2 ∂μ
      (∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        IsCompact (K s) ∧ IsCompact (L s) ∧ Convex ℝ (K s) ∧
        (∀ x ∈ K s, -x ∈ K s) ∧ (∀ x ∈ L s, -x ∈ L s) ∧
        closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
        closedBall (0:E) (1/2) ⊆ L s ∧ L s ⊆ closedBall 0 2 ∧
        (∀ j, Measurable (fun θ => aff s θ j)) ∧
        0 ≤ τ s ∧ τ s ≤ Cτ* |s| ∧ 0 ≤ δ s ∧ δ s ≤ Cδ* |s| ∧
        (∀ θ, |h (K s) θ-h (L s) θ| ≤ δ s) ∧
        (∀ θ, Real.sqrt ((b*κ)*∫ ξ : E, ‖P s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ τ s)) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        Real.sqrt (∫ θ, A s (L s) θ ∂ω (L s)) ≤ e*|s|) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        |(∫ θ, A s (K s) θ ∂ω (K s))-s^2*Q| ≤ e*s^2) := by
  intro E S μ b κ σ _D e₀ h ω Θ Φ fp gp f g P₁ J Qp Q hJ hLp hLg hK htan hF hFc hGc hv hg hSupport hGcont
  obtain ⟨Cδ,hCδ,δ,hδ,hGeom⟩ := manuscript_actual_original_reference_comparison_geometry K F F₀ p hpEven hK hFc hv hSupport
  obtain ⟨Cτ,hCτ,hTau⟩ := manuscript_actual_affine_radial_profile_tau_bound r q hq
  have hZero : Qp-2*manuscript_actual_mixed_moment_functional d r q fp+J=0 := by rw [hLp,hJ]; ring
  have hEta := manuscript_actual_polynomial_reference_eta_from_geometric_Q d r p hpEven q hq hZero
  have hW := manuscript_actual_original_C1_weighted_residual_geometric_centre
    d r K F F₀ G G₀ p q hq hJ hLg hK htan hF hFc hGc hv hg hSupport hGcont
  refine ⟨fun s=>Cτ*|s|,fun s=>Cδ*|s|,Cτ,Cδ,hCτ,hCδ,?_,hEta,?_⟩
  · refine ⟨δ,hδ,?_⟩
    intro s hs hsmall
    obtain ⟨hKc,hLc,hKconv,hKsym,hLsym,hKlo,hKhi,hLlo,hLhi,hDiff⟩ := hGeom s hs hsmall
    obtain ⟨hMeas,hτ⟩ := hTau s
    exact ⟨hKc,hLc,hKconv,hKsym,hLsym,hKlo,hKhi,hLlo,hLhi,hMeas,
      mul_nonneg hCτ (abs_nonneg _),le_rfl,mul_nonneg hCδ (abs_nonneg _),le_rfl,hDiff,hτ⟩
  · intro ε hε
    obtain ⟨a,ha,hRate⟩ := hW ε hε
    refine ⟨a,ha,?_⟩
    intro s hs hsmall
    exact (hRate s hs hsmall).2

end TuranConvex
