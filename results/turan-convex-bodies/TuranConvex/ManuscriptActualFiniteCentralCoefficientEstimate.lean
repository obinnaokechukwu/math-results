module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptActualCentralLatitudeChartAndWeight
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TuranConvex.ManuscriptActualFiniteCentralCoefficientGeometry
import TuranConvex.ManuscriptFiniteCentralCompactCoefficientBound

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- The actual central latitude has the same scalar frequency
estimate at all orders, without dyadic scaling. Compactness covers
the true orthogonal frames; the phase is exact on a margin wider
than the fixed central cutoff. -/
public theorem manuscript_actual_finite_central_coefficient_estimate
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let V := ℝ × E × E × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∃ Φ : V → ℝ, ∃ A : V → E, ∃ W : ℝ → ℝ, ∃ δ>0,
      (∀ j : ℕ, ContDiff ℝ j Φ ∧ ContDiff ℝ j A ∧ ContDiff ℝ j W) ∧
      tsupport W⊆Icc (-7/8:ℝ) (7/8) ∧
      (∀ (s : ℝ) (θ η : E) (y : ℝ), |y|≤9/10 →
        A (s,θ,η,y)=y • θ+k y • η ∧
          W y=(k y)^n/k y*manuscriptLatitudeCentralMask y) ∧
      (∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ y : ℝ, |y|≤9/10 → Φ (s,θ,η,y)=
          inner ℝ θ (X s (y • θ+k y • η))/h s θ) ∧
      ∀ (g : V → ℂ), (∀ j : ℕ, ContDiff ℝ j g) → ∀ N : ℕ,
        ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ ν : ℝ, ν≠0 →
          ‖∫ y : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,y))) * (Complex.ofReal (W y)*g (s,θ,η,y))‖ ≤
            C*min 1 ((|ν|⁻¹)^N) := by
  intro E V p G h X k
  obtain ⟨Φ,A,W,δ,hδ,hSmooth,hSupp,hActual,hPhysical,hData⟩ :=
    manuscript_actual_finite_central_coefficient_geometry d m n P he
  refine ⟨Φ,A,W,δ,hδ,hSmooth,hSupp,hActual,hPhysical,?_⟩
  intro g hg N
  exact manuscript_finite_central_compact_coefficient_bound d δ Φ W g (fun j => (hSmooth j).1)
    (fun j => (hSmooth j).2.2) hg hSupp hData N

end TuranConvex
