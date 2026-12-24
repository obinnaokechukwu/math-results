module

public import TuranConvex.ManuscriptActualFiniteCentralCoefficientEstimate
public import TuranConvex.ManuscriptExpJointCoeffSmoothFibres
import TuranConvex.ManuscriptActualFiniteCentralBoundaryJetRowsPhysical

open Filter Set MeasureTheory
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Exact actual central latitude jet expansion and the genuine
uniform estimates for each fixed coefficient. The original ambient
germ is retained locally in the signed shape parameter. -/
public theorem manuscript_actual_finite_central_boundary_jet_rows
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let V := ℝ × E × E × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∀ (q a : U → ℝ), (∀ j : ℕ, ContDiff ℝ j a) →
      ∀ b : ℝ, 0<b →
      (∀ (s : ℝ), |s|<b → ∀ θ w : E, ‖θ‖=1 →
        q (s,θ,w)=inner ℝ θ (X s w)/h s θ) →
      ∃ Φ : V → ℝ, ∃ W : ℝ → ℝ, ∃ C : ℕ → ℕ → V → ℂ, ∃ δ>0,
        (∀ n : ℕ, ContDiff ℝ n Φ ∧ ContDiff ℝ n W) ∧
        (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
        tsupport W⊆Icc (-7/8:ℝ) (7/8) ∧
        (∀ y : ℝ, |y|≤9/10 → W y=(k y)^n/k y*manuscriptLatitudeCentralMask y) ∧
        (∀ j p N : ℕ, ∃ B≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E,
          ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ ν : ℝ, ν≠0 →
          ‖∫ y : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,y))) *
              (Complex.ofReal (W y)*C j p (s,θ,η,y))‖ ≤ B*min 1 ((|ν|⁻¹)^N)) ∧
        ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ y : ℝ, |y|≤7/8 → ∀ (z : ℂ) (j : ℕ),
            let w := y • θ+k y • η
            iteratedDeriv j (fun v : ℝ => Complex.exp (z*Complex.ofReal (q (v,θ,w)))*
              Complex.ofReal (a (v,θ,w))) s =
              Complex.exp (z*Complex.ofReal (Φ (s,θ,η,y)))*
                (∑ p ∈ Finset.range (j+1), z^p*C j p (s,θ,η,y)) := by
  exact manuscript_actual_finite_central_boundary_jet_rows_physical d m n P he

end TuranConvex
