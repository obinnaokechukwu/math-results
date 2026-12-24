module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TuranConvex.ManuscriptScaledCapRadialWeightRow
import TuranConvex.ManuscriptActualFiniteScaledCapPhaseNonstationary

open Set Metric
open scoped BigOperators ContDiff
namespace TuranConvex

/-- Actual scaled cap chart/phase/weight with the genuine derivative lower bound on the active annulus; no scalar Min or nested compact witness scope. -/
public theorem manuscript_actual_finite_scaled_cap_coefficient_geometry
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
      ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
        ∀ R : ℝ, 0<R → R≤2/3 → ∀ w : ℝ, w ∈ Icc (1/2:ℝ) (9/8) →
          (1/8:ℝ)≤|deriv (fun r : ℝ => Φ (s,θ,η,R,r)) w| := by
  intro E V p G h X k
  obtain ⟨Φ,hΦ,δ,hδ,hData⟩ := manuscript_actual_finite_scaled_cap_phase_nonstationary d m P he ε hε
  obtain ⟨W,hW,hSupp,hActual⟩ := manuscript_scaled_cap_radial_weight_row n
  refine ⟨Φ,W,δ,hδ,fun n => ⟨hΦ n,hW n⟩,hSupp,hActual,?_,?_⟩
  · intro s hs θ η hθ hη ho R hR hR₂
    exact (hData s hs θ η hθ hη ho R hR hR₂).1
  intro s hs θ η hθ hη ho R hR hR₂ w hw
  exact (hData s hs θ η hθ hη ho R hR hR₂).2 w hw

end TuranConvex
