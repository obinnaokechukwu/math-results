module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptActualCentralLatitudeChartAndWeight
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFiniteCentralPhaseNonstationary

open Set Metric
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Actual central chart and weight, and genuine nonstationary derivative on the fixed active support margin. -/
public theorem manuscript_actual_finite_central_coefficient_geometry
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
      ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ y : ℝ, |y|≤7/8 → (1/4:ℝ)≤deriv (fun r : ℝ => Φ (s,θ,η,r)) y := by
  intro E V p G h X k
  obtain ⟨Φ,hΦ,δ,hδ,hData⟩ := manuscript_actual_finite_central_phase_nonstationary d m P he
  obtain ⟨A,W,hAW,hSupp,hActual⟩ := manuscript_actual_central_latitude_chart_and_weight (E := E) n
  refine ⟨Φ,A,W,δ,hδ,fun n => ⟨hΦ n,hAW n⟩,hSupp,hActual,?_,?_⟩
  · intro s hs θ η hθ hη ho
    exact (hData s hs θ η hθ hη ho).1
  intro s hs θ η hθ hη ho y hy
  exact (hData s hs θ η hθ hη ho).2 y hy

end TuranConvex
