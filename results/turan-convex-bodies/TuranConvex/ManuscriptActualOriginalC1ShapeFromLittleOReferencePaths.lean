module
public import TuranConvex.ManuscriptActualFixedReferenceShapeCutoffLittleO
public import TuranConvex.ManuscriptActualOriginalC1QuadraticResidualApproximation
import TuranConvex.ManuscriptShapeRateFromArbitrarilySmallQuadraticReference
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal Pointwise ComplexConjugate
namespace TuranConvex

/-- The final order-of-limits shape argument for the original C¹ body
path, with the true Fourier comparison as its actual mechanism. The
reference-path provider is the little-o reference norm
and weighted variation data, not a supplied extremal-value or shape
bound. Once that provider is proved, this consumes it at a single
fixed reference polynomial before choosing the small-s cutoff. -/
public theorem manuscript_actual_original_C1_shape_from_little_o_reference_paths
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
    let D_K := fun s (f : E → ℝ) =>
      let Ff := compareShapeVariation_manuscriptLiteralFourier (fun x => (f x : ℂ))
      let CK := fun x : E => ((μ.real (K s) : ℂ)⁻¹) *
        compareShapeVariation_literalAutocorrelation ((K s).indicator (fun _ : E => (1 : ℂ))) x
      κ * ∫ ξ : E, ‖Ff ξ-compareShapeVariation_manuscriptLiteralFourier CK ξ‖ ∂μ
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
    (∀ p : MvPolynomial (Fin (d+1)) ℝ,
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
        |(∫ θ, A s (K s) θ ∂ω (K s))-s^2*Q p| ≤ e*s^2)) →
    ∀ ε > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
      let V := manuscriptComplexTuranValue (K s)/μ.real (K s)-1
      0 ≤ V ∧ V ≤ ε*s^2 ∧
      ∀ f : E → ℝ, ManuscriptRealTuranAdmissible (K s) f → μ.real (K s) ≤ ∫ x, f x →
        D_K s f ≤ ε* |s| := by
  intro E S μ b κ σ D e₀ h ω Θ Φ Q D_K hK htan hF hFc hGc hv hg hSupport hGcont hReference
  let M := (2:ℝ)^(d+1)
  let C := M^2*(4*Real.sqrt M+5)
  have hC : 0 ≤ C := by dsimp only [C,M]; positivity
  let V (s : ℝ) := manuscriptComplexTuranValue (K s)/μ.real (K s)-1
  let Comp (s : ℝ) (f : E → ℝ) := ManuscriptRealTuranAdmissible (K s) f ∧ μ.real (K s) ≤ ∫ x, f x
  have hRate := manuscript_shape_rate_from_arbitrarily_small_quadratic_reference V D_K Comp
    (M^2) C (sq_nonneg M) hC
  have hRef : ∀ z > 0, ∃ Q' : ℝ, |Q'| ≤ z ∧
      ∀ e > 0, ∃ a > 0, ∀ s : ℝ, s ≠ 0 → |s| < a →
        let B := (4*Q'+e)*s^2
        0 ≤ V s ∧ V s ≤ M^2*B ∧
        ∀ f : E → ℝ, Comp s f → D_K s f ≤ C*(Real.sqrt B+B) := by
    intro z hz
    obtain ⟨p,hpe,_,hQ⟩ := manuscript_actual_original_C1_quadratic_residual_approximation
      K F F₀ G G₀ hK htan hF hFc hGc hv hg hSupport hGcont z hz
    obtain ⟨r,q,τ,δ,Cτ,Cδ,hCτ,hCδ,hData,hEta,hW⟩ := hReference p hpe
    let L := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ 1+s*MvPolynomial.eval θ.val.ofLp p}
    have hQsmall : |Q p| ≤ z := hQ
    refine ⟨Q p,hQsmall,?_⟩
    intro e he
    obtain ⟨a,ha,hActual⟩ := manuscript_actual_fixed_reference_shape_cutoff_little_o
      r K L q τ δ (Q p) Cτ Cδ hCτ hCδ hData hEta hW e he
    refine ⟨a,ha,?_⟩
    intro s hs hsmall
    obtain ⟨hV0,hV,hDist⟩ := hActual s hs hsmall
    exact ⟨hV0,hV,fun f hf => hDist f hf.1 hf.2⟩
  intro ε hε
  obtain ⟨a,ha,hActual⟩ := hRate hRef ε hε
  refine ⟨a,ha,?_⟩
  intro s hs hsmall
  obtain ⟨hV0,hV,hDist⟩ := hActual s hs hsmall
  exact ⟨hV0,hV,fun f hf hI => hDist f ⟨hf,hI⟩⟩

end TuranConvex
