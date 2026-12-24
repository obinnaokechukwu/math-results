module
public import TuranConvex.ManuscriptActualOriginalC1AffineWeightedMixedVariation
public import TuranConvex.ManuscriptActualPolynomialReferenceC1Path
import Mathlib.Tactic.Positivity

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace TuranConvex

/-- The genuine polynomial reference body L_s has eta=o(|s|) for the
same finite continuous affine centre q, once its exact true weighted
quadratic coefficient vanishes. This is the required reference provider
rate; no O(s²) norm or stronger Taylor claim is used. -/
public theorem manuscript_actual_polynomial_reference_eta_little_o
    (d r : ℕ) (p : MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ z:Fin (d+1)→ℝ,MvPolynomial.eval (fun i=>-z i) p=MvPolynomial.eval z p)
    (q : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1→Fin (r+1)→ℝ)
    (hq : ∀ j,Continuous (fun θ=>q θ j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let B := closedBall (0:E) 1
    let b := μ.real B
    let σ := (μ.toSphere univ)⁻¹ • μ.toSphere
    let D : ℝ := d+1
    let e : S := ⟨EuclideanSpace.basisFun (Fin (d+1)) ℝ 0,by
      rw [mem_sphere,dist_zero_right]
      exact (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0⟩
    let g := fun θ:S=>MvPolynomial.eval θ.val.ofLp p
    let V := compareShapeVariation_polynomialTangentGradient (d+1) p
    let L := fun s:ℝ=>{x:E | ∀ θ:S, inner ℝ x θ.val≤1+s*g θ}
    let h := fun s (θ:S)=>sSup ((fun y=>inner ℝ (θ:E) y) '' L s)
    let ω := fun s=>σ.withDensity (fun θ=>↑(Real.toNNReal (((h s θ)^(d+1))⁻¹)))
    let Θ := fun s=>compareShapeVariation_manuscriptLiteralFourier
      ((L s).indicator (fun _ : E => (↑((μ.real (L s))⁻¹):ℂ)))
    let ψ := fun (s:ℝ) (θ:S) (t:ℝ)=>Θ s ((t/h s θ)•(θ:E))
    let a := fun (s:ℝ) (θ:S) (j:Fin (r+1))=>(if j=0 then 1 else 0)+s*q θ j
    let Paff := fun (s:ℝ) (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (a s θ)) (t•(e:E))
    let P := fun (θ:S) (t:ℝ)=>Complex.ofReal b⁻¹*
      compareShapeVariation_manuscriptLiteralFourier
        (manuscriptBallPolynomialDensity (d+1) r (q θ)) (t•(e:E))
    let κ := b*((2*Real.pi)^(d+1))⁻¹
    let J := ∫ θ:S,κ*(∫ ξ:E,‖P θ ‖ξ‖‖^2 ∂μ) ∂σ
    let Qp := D/2*(∫ θ:S,‖V θ.val‖^2 ∂σ)-
      D^2*((∫ θ:S,(g θ)^2 ∂σ)-(∫ θ:S,g θ ∂σ)^2)
    let A := fun s θ=>κ*(∫ ξ:E,‖Paff s θ ‖ξ‖-ψ s θ ‖ξ‖‖^2 ∂μ)
    Qp-2*manuscript_actual_mixed_moment_functional d r q g+J=0 →
    ∀ ε>0,∃ δ>0,∀ s:ℝ,s≠0→|s|<δ→
      Real.sqrt (∫ θ:S,A s θ ∂ω s)≤ε* |s| := by
  intro E S μ B b σ D e g V L h ω Θ ψ a Paff P κ J Qp A hZero
  obtain ⟨δp,hδp,hData⟩ := manuscript_actual_polynomial_reference_C1_path d p he
  let p₀ := fun x:E=>MvPolynomial.eval x.ofLp p
  let K := fun s:ℝ=>if |s|<δp then L s else B
  let F := fun (s:ℝ) (x:E)=>if |s|<δp then p₀ x else 0
  let G := fun (s:ℝ) (x:E)=>if |s|<δp then V x else 0
  obtain ⟨hK,htan,hF,hFc,hGc,hv,hg,hSupport,hGcont,hLocal⟩ := hData
  have hW := manuscript_actual_original_C1_affine_weighted_mixed_variation
    d r K F p₀ G V q hq hK htan hF hFc hGc hv hg hSupport hGcont
  let hK' := fun s (θ:S)=>sSup ((fun y=>inner ℝ (θ:E) y) '' K s)
  let ωK := fun s=>σ.withDensity (fun θ=>↑(Real.toNNReal (((hK' s θ)^(d+1))⁻¹)))
  let ΘK := fun s=>compareShapeVariation_manuscriptLiteralFourier
    ((K s).indicator (fun _ : E => (↑((μ.real (K s))⁻¹):ℂ)))
  let ψK := fun (s:ℝ) (θ:S) (t:ℝ)=>ΘK s ((t/hK' s θ)•(θ:E))
  let AK := fun s θ=>κ*(∫ ξ:E,‖Paff s θ ‖ξ‖-ψK s θ ‖ξ‖‖^2 ∂μ)
  intro ε hε
  obtain ⟨δW,hδW,hWε⟩ := hW (ε^2) (by positivity)
  refine ⟨min δp δW,lt_min hδp hδW,?_⟩
  intro s hs hsmall
  have hsp := hsmall.trans_le (min_le_left _ _)
  have hsW := hsmall.trans_le (min_le_right _ _)
  have hBody : K s=L s := (hLocal s hsp).1
  have hh : |(∫ θ:S,AK s θ ∂ωK s)-s^2*(Qp-2*manuscript_actual_mixed_moment_functional d r q g+J)|≤ε^2*s^2 :=
    (hWε s hs hsW).2
  rw [hZero,mul_zero,sub_zero] at hh
  have hEq : (∫ θ:S,AK s θ ∂ωK s)=∫ θ:S,A s θ ∂ω s := by
    dsimp only [AK,ωK,ψK,hK',ΘK]
    rw [hBody]
  rw [hEq] at hh
  calc
    _ ≤ Real.sqrt (ε^2*s^2) := Real.sqrt_le_sqrt (le_of_abs_le hh)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg hε.le]

end TuranConvex
