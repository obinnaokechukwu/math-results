module

public import TuranConvex.CompareShapeVariationManuscriptLiteralFourierPairing
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryFluxLimit
import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkRows
import TuranConvex.ManuscriptActualLiteralFourierMassFromBulk
import TuranConvex.ManuscriptActualFourierBoundaryScalarFromFlux

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Original normalized Fourier boundary formula for the full finite
polynomial family. The angular density is the actual signed star
determinant divided by the actual support height; the tangent
determinant adapter identifies this as det M. The formula comes from
compact physical FTC and a true inner boundary limit. -/
public theorem manuscript_actual_finite_polynomial_fourier_boundary_formula
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let μ : Measure E := volume
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t : ℝ), t≠0 →
      let c := Complex.ofReal ((μ.real (K s))⁻¹)
      let ξ := (t/h s θ.val) • θ.val
      let q := fun w : S => inner ℝ θ.val (X s w.val)/h s θ.val
      compareShapeVariation_manuscriptLiteralFourier ((K s).indicator (fun _ => c)) ξ =
        (Complex.I*Complex.ofReal (h s θ.val/t)*c) *
          ∫ w : S, ((A s w.val).det/h s w.val*inner ℝ θ.val w.val) •
            Complex.exp (Complex.I*Complex.ofReal (-(t*q w))) ∂μ.toSphere := by
  intro E S μ p G Y h X K A
  obtain ⟨δF,hδF,hFlux⟩ := manuscript_actual_finite_polynomial_boundary_flux_limit d m P he
  obtain ⟨δG,hδG,hGeometry⟩ := manuscript_actual_finite_polynomial_fourier_bulk_rows d m P he
  let δ := min δF δG
  refine ⟨δ,lt_min hδF hδG,?_⟩
  intro s hs θ t ht c ξ q
  have hsF := hs.trans_le (min_le_left δF δG)
  have hsG := hs.trans_le (min_le_right δF δG)
  obtain ⟨hK,hHeight,hBulk⟩ := hGeometry s hsG θ t
  let ζ := Complex.I*Complex.ofReal (-t/h s θ.val)
  let κ := fun w : S => (-t/h s θ.val)*inner ℝ θ.val (X s w.val)
  let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
  let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
  let M := fun w : S => (A s w.val).det
  let B := fun w : S => M w*((h s w.val)⁻¹*inner ℝ w.val θ.val)
  let ρ := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
  let I := ∫ v : S × ℝ, M v.1 • f v ∂ρ
  let J := ∫ w : S, B w • e (w,1) ∂μ.toSphere
  have hFluxEq : ζ*I=J := hFlux s hsF θ t
  have hMass : compareShapeVariation_manuscriptLiteralFourier ((K s).indicator (fun _ => c)) ξ=c*I :=
    manuscript_actual_literal_fourier_mass_from_bulk (K s) hK ξ c I hBulk
  rw [hMass]
  exact manuscript_actual_fourier_boundary_scalar_from_flux μ.toSphere t (h s θ.val)
    ht hHeight (fun w : S => inner ℝ θ.val (X s w.val)) M
    (fun w : S => h s w.val) (fun w : S => inner ℝ w.val θ.val)
    (fun w : S => inner ℝ θ.val w.val) (fun w => real_inner_comm θ.val w.val)
    c I hFluxEq

end TuranConvex
