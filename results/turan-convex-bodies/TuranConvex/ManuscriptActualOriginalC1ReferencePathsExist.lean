module
public import TuranConvex.ManuscriptActualPolynomialCentreGeometricIdentity
public import TuranConvex.ManuscriptActualPolynomialCentreC1Closure
public import TuranConvex.ManuscriptActualOriginalC1ReferenceProvider
public import TuranConvex.ManuscriptActualOriginalC1Density
public import TuranConvex.ManuscriptActualGeometricBSymmDiag

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate
namespace TuranConvex

/-- Every even reference polynomial has the original literal dedicated
affine spectral centre and all actual comparison reference rates.
This discharges precisely the formerly supplied reference-provider
premise of the original C¹ theorem. -/
public theorem manuscript_actual_original_C1_reference_paths_exist
    {d : ℕ}
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1))) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let b := μ.real (closedBall (0:E) 1)
    let κ := ((2*Real.pi)^(d+1))⁻¹
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := (d+1:ℕ)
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
    let Q := fun p : MvPolynomial (Fin (d+1)) ℝ =>
      let f (x : S) := F₀ x.val-MvPolynomial.eval x.val.ofLp p
      let g (x : S) := G₀ x.val-compareShapeVariation_polynomialTangentGradient (d+1) p x.val
      D/2*(∫ θ, ‖g θ‖^2 ∂σ)-D^2*((∫ θ,(f θ)^2 ∂σ)-(∫ θ,f θ ∂σ)^2)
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
    ∀ p : MvPolynomial (Fin (d+1)) ℝ,
      (∀ z : Fin (d+1) → ℝ, MvPolynomial.eval (fun i => -z i) p = MvPolynomial.eval z p) →
      ∃ (r : ℕ) (q : ℝ → S → Fin (r+1) → ℝ)
        (τ δ : ℝ → ℝ) (Cτ Cδ : ℝ),
      0 ≤ Cτ ∧ 0 ≤ Cδ ∧
      let L := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ 1+s*MvPolynomial.eval θ.val.ofLp p}
      let P := fun (s : ℝ) (θ : S) (t : ℝ) => Complex.ofReal b⁻¹ *
        compareShapeVariation_manuscriptLiteralFourier
          (manuscriptBallPolynomialDensity (d+1) r (q s θ)) (t • (e₀:E))
      let A := fun (s : ℝ) (X : Set E) (θ : S) => (b*κ) * ∫ ξ : E,
        ‖P s θ ‖ξ‖-Θ X ((‖ξ‖ / h X θ) • (θ:E))‖^2 ∂μ
      (∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        IsCompact (K s) ∧ IsCompact (L s) ∧ Convex ℝ (K s) ∧
        (∀ x ∈ K s, -x ∈ K s) ∧ (∀ x ∈ L s, -x ∈ L s) ∧
        closedBall (0:E) (1/2) ⊆ K s ∧ K s ⊆ closedBall 0 2 ∧
        closedBall (0:E) (1/2) ⊆ L s ∧ L s ⊆ closedBall 0 2 ∧
        (∀ j, Measurable (fun θ => q s θ j)) ∧
        0 ≤ τ s ∧ τ s ≤ Cτ* |s| ∧ 0 ≤ δ s ∧ δ s ≤ Cδ* |s| ∧
        (∀ θ, |h (K s) θ-h (L s) θ| ≤ δ s) ∧
        (∀ θ, Real.sqrt ((b*κ)*∫ ξ : E, ‖P s θ ‖ξ‖-Φ ‖ξ‖‖^2 ∂μ) ≤ τ s)) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        Real.sqrt (∫ θ, A s (L s) θ ∂ω (L s)) ≤ e*|s|) ∧
      (∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        |(∫ θ, A s (K s) θ ∂ω (K s))-s^2*Q p| ≤ e*s^2) := by
  intro E S μ b κ σ D e₀ h ω Θ Φ Q hK htan hF hFc hGc hv hg hSupport hGcont p hpEven
  obtain ⟨r,q,hq,hJ,hPair⟩ := manuscript_actual_polynomial_centre_geometric_identity d p hpEven
  let fp := fun θ:S=>MvPolynomial.eval θ.val.ofLp p
  let gp := fun θ:S=>compareShapeVariation_polynomialTangentGradient (d+1) p θ.val
  let f := fun θ:S=>F₀ θ.val
  let g := fun θ:S=>G₀ θ.val
  have hLp : manuscript_actual_mixed_moment_functional d r q fp=
      manuscript_actual_C1_geometric_Q d fp gp :=
    (hPair p).trans (manuscript_actual_geometric_B_symm_diag d fp fp gp gp).2
  have hDensity (ε:ℝ) (hε:0<ε) : ∃ Q:MvPolynomial (Fin (d+1)) ℝ,
      ∀ θ:S, |MvPolynomial.eval θ.val.ofLp Q-f θ|≤ε ∧
        ‖compareShapeVariation_polynomialTangentGradient (d+1) Q θ.val-g θ‖≤ε := by
    obtain ⟨Q,_,hApprox⟩ := manuscript_actual_original_C1_density
      K F F₀ G G₀ hK htan hF hv hg hSupport hGcont ε hε
    exact ⟨Q,fun θ=>⟨(hApprox θ).1.le,(hApprox θ).2.le⟩⟩
  have hLg₀ := manuscript_actual_polynomial_centre_C1_closure d r p q hq f g
    hFc.domRestrict hGc.domRestrict hPair hDensity
  have hLg : manuscript_actual_mixed_moment_functional d r q f=
      manuscript_actual_C1_geometric_B d f fp g gp :=
    hLg₀.trans (manuscript_actual_geometric_B_symm_diag d fp f gp g).1
  obtain ⟨τ,δ,Cτ,Cδ,hCτ,hCδ,hData,hEta,hW⟩ :=
    manuscript_actual_original_C1_reference_provider r K F F₀ G G₀ p hpEven q hq
      hJ hLp hLg hK htan hF hFc hGc hv hg hSupport hGcont
  exact ⟨r,(fun s θ j=>(if j=0 then 1 else 0)+s*q θ j),τ,δ,Cτ,Cδ,hCτ,hCδ,hData,hEta,hW⟩

end TuranConvex
