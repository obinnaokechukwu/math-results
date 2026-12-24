module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TuranConvex.ManuscriptActualFinitePolynomialStarSignedPolar
import TuranConvex.ManuscriptActualFinitePolynomialFourierBulkInputs
import TuranConvex.ManuscriptActualFourierSignedPolarFubiniReweight

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Actual compact-body measurability, positive height and physical Fourier
bulk equality through the true signed-polar chart of the original polynomial
family. All rows hold on their actual common neighborhood. -/
public theorem manuscript_actual_finite_polynomial_fourier_bulk_rows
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
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t : ℝ),
      let ξ := (t/h s θ.val) • θ.val
      let κ := fun w : S => (-t/h s θ.val)*inner ℝ θ.val (X s w.val)
      let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
      let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
      let M := fun w : S => (A s w.val).det
      let ρ := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
      let I := ∫ v : S × ℝ, M v.1 • f v ∂ρ
      let fPhys := fun x : E => Complex.exp (Complex.ofReal (-inner ℝ x ξ)*Complex.I)
      MeasurableSet (K s) ∧ 0<h s θ.val ∧ (∫ x in K s, fPhys x ∂μ)=I := by
  intro E S μ p G Y h X K A
  obtain ⟨δP,hδP,hPolar⟩ := manuscript_actual_finite_polynomial_star_signed_polar d m P he
  obtain ⟨δG,hδG,hInputs⟩ := manuscript_actual_finite_polynomial_fourier_bulk_inputs d m P he
  let δ := min δP δG
  refine ⟨δ,lt_min hδP hδG,?_⟩
  intro s hs θ t ξ κ e f M ρ I fPhys
  have hsP := hs.trans_le (min_le_left δP δG)
  have hsG := hs.trans_le (min_le_right δP δG)
  obtain ⟨hK,hHeight,hec,hPhys,hI⟩ := hInputs s hsG θ t
  have hPolarEq : (∫ x in K s, fPhys x ∂μ) =
      ∫ w : S, (∫ r in Ioc (0:ℝ) 1, (r^d*M w) • e (w,r)) ∂μ.toSphere :=
    hPolar s hsP fPhys e hec hPhys
  refine ⟨hK,hHeight,?_⟩
  exact manuscript_actual_fourier_signed_polar_fubini_reweight μ.toSphere
    ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)) d M e
    (∫ x in K s, fPhys x ∂μ) hI hPolarEq

end TuranConvex
