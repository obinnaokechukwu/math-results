module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptActualFinitePolynomialCutoffFluxGaugeGeometry
import TuranConvex.ManuscriptActualCutoffFluxPhysicalRowsFromGauge

open Set Metric MeasureTheory
open scoped BigOperators Topology
namespace TuranConvex

/-- The literal physical cutoff derivative has zero integral on its own
body and agrees with the exact positive star ray flux profile. -/
public theorem manuscript_actual_finite_polynomial_cutoff_flux_physical_rows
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
    let _T := fun (s : ℝ) (x : E) => ‖x‖ • X s (‖x‖⁻¹ • x)
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t ε : ℝ), 0<ε → ε<1 →
      let ζ := Complex.I*Complex.ofReal (-t/h s θ.val)
      let C := fun r : ℝ => Real.smoothTransition ((1-r)/ε)
      let D := fun r : ℝ => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
      let B := fun w : S => (h s w.val)⁻¹*inner ℝ w.val θ.val
      let e := fun v : S × ℝ => Complex.exp
        (ζ*Complex.ofReal (v.2*inner ℝ θ.val (X s v.1.val)))
      let ex := fun y : E => Complex.exp (ζ*Complex.ofReal (inner ℝ θ.val y))
      let F := fun y : E => ex y*Complex.ofReal (C (gauge (K s) y))
      let f := fun y : E => fderiv ℝ F y θ.val
      let g := fun v : S × ℝ => e v*(ζ*Complex.ofReal (C v.2)-Complex.ofReal (D v.2*B v.1))
      (∀ w : E, ‖w‖=1 → (1/2:ℝ)≤h s w) ∧
      (∫ y in K s, f y ∂μ)=0 ∧
      (∀ (w:S) (r:ℝ), 0<r → f (r • X s w.val)=g (w,r)) := by
  intro E S μ p G Y h X K T
  obtain ⟨δ,hδ,hGeo⟩ := manuscript_actual_finite_polynomial_cutoff_flux_gauge_geometry d m P he
  refine ⟨δ,hδ,?_⟩
  intro s hs θ t ε hε hε₁ ζ C D B e ex F f g
  obtain ⟨hKC,hKV,hNhd,hTsur,h₀,hGaugeEq,hH,hgd⟩ := hGeo s hs
  obtain ⟨hZero,hR⟩ := manuscript_actual_cutoff_flux_physical_rows_from_gauge
    (K s) hKC hKV hNhd (X s) (T s) (fun _ => rfl) hTsur h₀ hGaugeEq
    (h s) hH hgd θ t ε hε hε₁
  exact ⟨hH,hZero,hR⟩

end TuranConvex
