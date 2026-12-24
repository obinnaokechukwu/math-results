module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptActualFinitePolynomialStarSignedPolar
import TuranConvex.ManuscriptActualFinitePolynomialCutoffFluxPhysicalRows
import TuranConvex.ManuscriptActualFinitePolynomialCutoffFluxContinuousRows
import TuranConvex.ManuscriptActualUnitRadialProductFluxFromZero

open Set Metric MeasureTheory
open scoped BigOperators Topology
namespace TuranConvex

/-- The exact physical cutoff flux identity for the original full finite
support family. The zero flux is obtained from compact directional FTC
in physical Haar coordinates, then changed by the actual signed
same-body star chart. Both integrals are over the true radius cutoff. -/
public theorem manuscript_actual_finite_polynomial_cutoff_flux_identity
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
    let A := fun (s : ℝ) (x : E) =>
      manuscriptStarHomogeneousDifferential (X s) x (fderiv ℝ (X s) (‖x‖⁻¹ • x))
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t ε : ℝ), 0<ε → ε<1 →
      let ζ := Complex.I*Complex.ofReal (-t/h s θ.val)
      let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
      let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
      let B := fun w : S => (h s w.val)⁻¹*inner ℝ w.val θ.val
      let e := fun v : S × ℝ => Complex.exp
        (ζ*Complex.ofReal (v.2*inner ℝ θ.val (X s v.1.val)))
      let M := fun v : S × ℝ => v.2^d*(A s v.1.val).det
      let ρ := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
      ζ*(∫ v : S × ℝ, M v • (e v*Complex.ofReal (C v.2)) ∂ρ) =
        ∫ v : S × ℝ, M v • (e v*Complex.ofReal (D v.2*B v.1)) ∂ρ := by
  intro E S μ p G Y h X A
  let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤h s θ.val}
  obtain ⟨δR,hδR,hRows⟩ := manuscript_actual_finite_polynomial_cutoff_flux_physical_rows d m P he
  obtain ⟨δC,hδC,hCont⟩ := manuscript_actual_finite_polynomial_cutoff_flux_continuous_rows d m P he
  obtain ⟨δP,hδP,hPolar⟩ := manuscript_actual_finite_polynomial_star_signed_polar d m P he
  let δ := min δR (min δC δP)
  refine ⟨δ,lt_min hδR (lt_min hδC hδP),?_⟩
  intro s hs θ t ε hε hε₁ ζ C D B e M ρ
  have hsR := hs.trans_le (min_le_left δR (min δC δP))
  have hsRest := hs.trans_le (min_le_right δR (min δC δP))
  have hsC := hsRest.trans_le (min_le_left δC δP)
  have hsP := hsRest.trans_le (min_le_right δC δP)
  let ex := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ.val y))
  let F := fun y : E => ex y*Complex.ofReal (C (gauge (K s) y))
  let f := fun y : E => fderiv ℝ F y θ.val
  let g := fun v : S × ℝ => e v*(ζ*Complex.ofReal (C v.2)-Complex.ofReal (D v.2*B v.1))
  obtain ⟨hH,hZero,hR⟩ := hRows s hsR θ t ε hε hε₁
  obtain ⟨hCc,hDc,hBc,hEc,hg,hMc⟩ := hCont s hsC hH θ t ε hε hε₁
  have hZeroIter : (∫ w : S, (∫ r in Ioc (0:ℝ) 1,
      M (w,r) • g (w,r)) ∂μ.toSphere)=0 :=
    (hPolar s hsP f g hg hR).symm.trans hZero
  exact manuscript_actual_unit_radial_product_flux_from_zero μ.toSphere ζ C D B e M
    hCc hDc hBc hEc hMc hZeroIter

end TuranConvex
