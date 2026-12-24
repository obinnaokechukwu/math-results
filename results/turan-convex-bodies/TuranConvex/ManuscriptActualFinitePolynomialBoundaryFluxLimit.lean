module

public import TuranConvex.ManuscriptStarHomogeneousChartABI
public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.Determinant
import TuranConvex.ManuscriptActualFinitePolynomialCutoffFluxIdentity
import TuranConvex.ManuscriptActualFinitePolynomialBoundaryFluxAngularRows
import TuranConvex.ManuscriptActualCompactRadialWeightedPhaseBounds
import TuranConvex.ManuscriptActualWeightedRadialPhaseFluxLimitFromCutoffs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TuranConvex.ManuscriptActualWeightedCutoffFluxFromPhysicalEquality

open Set Metric MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- True boundary flux after eliminating the actual inner cutoff
for the original full finite polynomial family. Both integrals keep
the one actual normalized phase and the actual signed star determinant. -/
public theorem manuscript_actual_finite_polynomial_boundary_flux_limit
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
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ (θ:S) (t : ℝ),
      let ζ := Complex.I*Complex.ofReal (-t/h s θ.val)
      let κ := fun w : S => (-t/h s θ.val)*inner ℝ θ.val (X s w.val)
      let e := fun v : S × ℝ => Complex.exp (Complex.I*Complex.ofReal (κ v.1*v.2))
      let f := fun v : S × ℝ => Complex.ofReal (v.2^d)*e v
      let M := fun w : S => (A s w.val).det
      let B := fun w : S => M w*((h s w.val)⁻¹*inner ℝ w.val θ.val)
      let ρ := μ.toSphere.prod ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1))
      ζ*(∫ v : S × ℝ, M v.1 • f v ∂ρ) = ∫ w : S, B w • e (w,1) ∂μ.toSphere := by
  intro E S μ p G Y h X A
  obtain ⟨δ₁,hδ₁,hFlux⟩ := manuscript_actual_finite_polynomial_cutoff_flux_identity d m P he
  obtain ⟨δ₂,hδ₂,hAngular⟩ := manuscript_actual_finite_polynomial_boundary_flux_angular_rows d m P he
  let δ := min δ₁ δ₂
  refine ⟨δ,lt_min hδ₁ hδ₂,?_⟩
  intro s hs θ t ζ κ e f M B ρ
  have hs₁ := hs.trans_le (min_le_left δ₁ δ₂)
  have hs₂ := hs.trans_le (min_le_right δ₁ δ₂)
  obtain ⟨hMc,hBc,hκ⟩ := hAngular s hs₂ θ t
  obtain ⟨hfc,L,hL,hAbs,hLip⟩ := manuscript_actual_compact_radial_weighted_phase_bounds d κ hκ
  let C := fun (ε r : ℝ) => Real.smoothTransition ((1-r)/ε)
  let D := fun (ε r : ℝ) => ε⁻¹*deriv Real.smoothTransition ((1-r)/ε)
  apply manuscript_actual_weighted_radial_phase_flux_limit_from_cutoffs μ.toSphere d κ M B hMc hBc ζ L hL
    hfc hAbs hLip
  intro ε hε hε₁
  have hActual := hFlux s hs₁ θ t ε hε hε₁
  exact manuscript_actual_weighted_cutoff_flux_from_physical_equality ρ d
    (-t/h s θ.val) (fun w : S => inner ℝ θ.val (X s w.val)) M
    (fun w : S => (h s w.val)⁻¹*inner ℝ w.val θ.val) (C ε) (D ε) hActual

end TuranConvex
