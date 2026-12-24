module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Determinant
import TuranConvex.ManuscriptActualFinitePolynomialNormalizedPhaseSmooth
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryAmplitudeSmooth
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryTangentDeterminant
import TuranConvex.ManuscriptActualFinitePolynomialFourierBoundaryFormula
import TuranConvex.ManuscriptStarHomogeneousChartABI
import Mathlib.Tactic.Ring

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Original high-frequency boundary formula rewritten with globally
smooth ACTUAL phase and amplitude on a common signed interval.
Exactly i/t is pulled outside the integral. No approximate profile,
frequency coefficient, or spherical chart is assumed. -/
public theorem manuscript_actual_finite_polynomial_fourier_boundary_smooth_rows
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let U := ℝ × E × E
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let ψ := fun (s t : ℝ) (θ : S) =>
      compareShapeVariation_manuscriptLiteralFourier
        ((K s).indicator (fun _ => Complex.ofReal ((μ.real (K s))⁻¹)))
        ((t/h s θ.val) • θ.val)
    ∃ q a : U → ℝ, (∀ n : ℕ, ContDiff ℝ n q ∧ ContDiff ℝ n a) ∧
      ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ : S,
        (∀ w : E, q (s,θ.val,w)=inner ℝ θ.val (X s w)/h s θ.val) ∧
        (∀ w : S,
          let n := (innerSL ℝ w.val).toLinearMap
          let projT := (LinearMap.id : E →ₗ[ℝ] E)-n.smulRight w.val
          let M := ((fderiv ℝ (X s) w.val).toLinearMap.comp projT)+n.smulRight w.val
          a (s,θ.val,w.val)=h s θ.val*(μ.real (K s))⁻¹*inner ℝ θ.val w.val*M.det) ∧
        ∀ t : ℝ, t≠0 → ψ s t θ=(Complex.I/Complex.ofReal t)*
          (∫ w : S, Complex.exp (Complex.I*Complex.ofReal (-(t*q (s,θ.val,w.val))))*
            Complex.ofReal (a (s,θ.val,w.val)) ∂μ.toSphere) := by
  intro E S μ U p G h X K ψ
  obtain ⟨q,hq,b,hb,hQ⟩ := manuscript_actual_finite_polynomial_normalized_phase_smooth d m P he
  obtain ⟨a,ha,c,hc,hA⟩ := manuscript_actual_finite_polynomial_boundary_amplitude_smooth d m P he
  obtain ⟨e,he₀,hT⟩ := manuscript_actual_finite_polynomial_boundary_tangent_determinant d m P he
  obtain ⟨f,hf,hPhysical⟩ := manuscript_actual_finite_polynomial_fourier_boundary_formula d m P he
  refine ⟨q,a,fun n => ⟨hq n,ha n⟩,min b (min c (min e f)),
    lt_min hb (lt_min hc (lt_min he₀ hf)),?_⟩
  intro s hs θ
  have hsB := hs.trans_le (min_le_left b (min c (min e f)))
  have hs₁ := hs.trans_le (min_le_right b (min c (min e f)))
  have hsC := hs₁.trans_le (min_le_left c (min e f))
  have hs₂ := hs₁.trans_le (min_le_right c (min e f))
  have hsE := hs₂.trans_le (min_le_left e f)
  have hsF := hs₂.trans_le (min_le_right e f)
  have hθ : ‖θ.val‖=1 := mem_sphere_zero_iff_norm.mp θ.property
  have hqEq (w : E) := hQ s hsB θ.val w hθ
  refine ⟨hqEq,hA s hsC θ,?_⟩
  intro t ht
  let v := (μ.real (K s))⁻¹
  let z := Complex.ofReal (h s θ.val)*Complex.ofReal v
  let H := fun w : S => Complex.exp (Complex.I*Complex.ofReal (-(t*q (s,θ.val,w.val))))
  let A := fun w : S =>
      manuscriptStarHomogeneousDifferential (X s) w.val (fderiv ℝ (X s) (‖w.val‖⁻¹ • w.val))
  let M := fun w : S => (A w).det/h s w.val
  let B := fun w : S => (M w*inner ℝ θ.val w.val) • H w
  have hz : (Complex.I/Complex.ofReal t)*z=
      Complex.I*Complex.ofReal (h s θ.val/t)*Complex.ofReal v := by
    simp only [z,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
    ring
  have hRow (w : S) : a (s,θ.val,w.val)=h s θ.val*v*inner ℝ θ.val w.val*M w := by
    rw [hA s hsC θ w]
    exact congrArg (fun r => h s θ.val*v*inner ℝ θ.val w.val*r) (hT s hsE w).2.2.symm
  have hEq : (∫ w : S, H w*Complex.ofReal (a (s,θ.val,w.val)) ∂μ.toSphere)=
      z*(∫ w : S, B w ∂μ.toSphere) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    change H w * Complex.ofReal (a (s,θ.val,w.val)) = z * B w
    rw [hRow]
    simp only [z,B,Complex.real_smul,Complex.ofReal_mul]
    ring
  have hOld : ψ s t θ=
      (Complex.I*Complex.ofReal (h s θ.val/t)*Complex.ofReal v)*
        (∫ w : S, B w ∂μ.toSphere) := by
    have hh := hPhysical s hsF θ t ht
    simpa only [ψ,v,B,M,A,H,hqEq] using hh
  change ψ s t θ=(Complex.I/Complex.ofReal t)*(∫ w : S,
    H w*Complex.ofReal (a (s,θ.val,w.val)) ∂μ.toSphere)
  rw [hOld,hEq,← mul_assoc,hz]

end TuranConvex
