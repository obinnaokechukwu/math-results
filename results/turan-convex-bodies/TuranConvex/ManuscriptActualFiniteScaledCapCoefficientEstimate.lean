module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TuranConvex.ManuscriptScaledCapRadialWeightRow
import TuranConvex.ManuscriptActualFiniteScaledCapCoefficientGeometry
import TuranConvex.ManuscriptFiniteScaledCapCompactCoefficientBound

open Set Metric MeasureTheory
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Decay of each genuine scalar rescaled cap coefficient row,
uniform over the original signed parameter, physical axis,
true transverse direction, and all positive physical dyadic scales.
The only variable g is a smooth coefficient to which the exact
parameter-frequency derivative recurrence is subsequently applied. -/
public theorem manuscript_actual_finite_scaled_cap_coefficient_estimate
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j))
    (ε : ℝ) (hε : |ε|=1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let V := ℝ × E × E × ℝ × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∃ Φ : V → ℝ, ∃ W : ℝ × ℝ → ℝ, ∃ δ>0,
      (∀ j : ℕ, ContDiff ℝ j Φ ∧ ContDiff ℝ j W) ∧
      (∀ R : ℝ, tsupport (fun w : ℝ => W (R,w))⊆Icc (1/2:ℝ) (9/8)) ∧
      (∀ R w : ℝ, |R*w|≤3/4 →
        W (R,w)=w^n/k (R*w)*manuscriptLatitudeCapMask (k (R*w))*
          manuscriptCapDyadicAnnularCutoff w) ∧
      (∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ R : ℝ, 0<R → R≤2/3 → ∀ w : ℝ, |R*w|≤4/5 →
          inner ℝ θ (X s ((ε*k (R*w)) • θ+(R*w) • η))/h s θ=
            ε+R^2*Φ (s,θ,η,R,w)) ∧
      ∀ (g : V → ℂ), (∀ j : ℕ, ContDiff ℝ j g) → ∀ N : ℕ,
        ∃ C≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ R : ℝ, 0<R → R≤2/3 → ∀ ν : ℝ, ν≠0 →
          ‖∫ w : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,R,w))) *
              (Complex.ofReal (W (R,w))*g (s,θ,η,R,w))‖ ≤ C*min 1 ((|ν|⁻¹)^N) := by
  intro E V p G h X k
  obtain ⟨Φ,W,δ,hδ,hSmooth,hSupp,hActual,hPhysical,hData⟩ :=
    manuscript_actual_finite_scaled_cap_coefficient_geometry d m n P he ε hε
  refine ⟨Φ,W,δ,hδ,hSmooth,hSupp,hActual,hPhysical,?_⟩
  intro g hg N
  exact manuscript_finite_scaled_cap_compact_coefficient_bound d δ Φ W g (fun j => (hSmooth j).1)
    (fun j => (hSmooth j).2) hg hSupp hData N

end TuranConvex
