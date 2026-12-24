module
public import TuranConvex.ManuscriptActualOriginalC1AffineWeightedMixedVariation
public import TuranConvex.ManuscriptActualC1GeometricQDifference
public import TuranConvex.ManuscriptActualPolynomialIntrinsicChartDerivative
import Mathlib.Tactic.Abel

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate BigOperators
namespace TuranConvex

/-- The actual weighted affine mixed residual coefficient is exactly
geometric Q(g−p) when the same true centre has squared norm Q(p)
and genuine mixed moment B(g,p). No heavy Fourier result is
re-elaborated here; this binds the real coefficient algebra. -/
public theorem manuscript_actual_original_C1_weighted_residual_geometric_centre
    (d r : ℕ)
    (K : ℝ → Set (EuclideanSpace ℝ (Fin (d+1))))
    (F : ℝ → EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (F₀ : EuclideanSpace ℝ (Fin (d+1)) → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (G₀ : EuclideanSpace ℝ (Fin (d+1)) → EuclideanSpace ℝ (Fin (d+1)))
    (p : MvPolynomial (Fin (d+1)) ℝ)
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
    let _Q₀ := D/2*(∫ θ:S, ‖G₀ θ.val‖^2 ∂σ) -
      D^2*((∫ θ:S,(F₀ θ.val)^2 ∂σ)-(∫ θ:S,F₀ θ.val ∂σ)^2)
    let fp := fun θ:S=>MvPolynomial.eval θ.val.ofLp p
    let gp := fun θ:S=>compareShapeVariation_polynomialTangentGradient (d+1) p θ.val
    let g₀ := fun θ:S=>G₀ θ.val
    let Qp := manuscript_actual_C1_geometric_Q d fp gp
    let Qr := manuscript_actual_C1_geometric_Q d (fun θ=>g θ-fp θ) (fun θ=>g₀ θ-gp θ)
    J=Qp →
    manuscript_actual_mixed_moment_functional d r q g=manuscript_actual_C1_geometric_B d g fp g₀ gp →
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
      |(∫ θ:S,Aaff s θ ∂ω s)-s^2*Qr|≤ε*s^2 := by
  intro E S h g μ σ B₀ b e Θ ψ Φ P κ J a Paff ω Aaff D Q₀ fp gp g₀ Qp Qr hJ hLg hK htan hF hFc hGc hv hg hSupport hGcont
  have hfp : Continuous fp :=
    (compareShapeVariation_euclideanPolynomial_contDiff (d+1) p).continuous.comp continuous_subtypeVal
  have hgp : Continuous gp :=
    (compareShapeVariation_polynomialTangentGradient_properties (d+1) p).1.comp continuous_subtypeVal
  have hQ0 : manuscript_actual_C1_geometric_Q d g g₀=Q₀ := by
    change ((↑(d+1:ℕ):ℝ)/2*(∫ θ:S,‖g₀ θ‖^2 ∂σ)-
        (↑(d+1:ℕ):ℝ)^2*((∫ θ:S,(g θ)^2 ∂σ)-(∫ θ:S,g θ ∂σ)^2))=_
    rw [Nat.cast_succ]
  have hqdiff : Qr=manuscript_actual_C1_geometric_Q d g g₀+Qp-
      2*manuscript_actual_C1_geometric_B d g fp g₀ gp :=
    manuscript_actual_C1_geometric_Q_difference d g fp g₀ gp hFc.domRestrict hfp hGc.domRestrict hgp
  rw [hQ0,←hJ,←hLg] at hqdiff
  have hCoeff : Qr=Q₀-2*manuscript_actual_mixed_moment_functional d r q g+J :=
    hqdiff.trans (by abel)
  rw [hCoeff]
  exact manuscript_actual_original_C1_affine_weighted_mixed_variation d r K F F₀ G G₀ q hq
    hK htan hF hFc hGc hv hg hSupport hGcont

end TuranConvex
