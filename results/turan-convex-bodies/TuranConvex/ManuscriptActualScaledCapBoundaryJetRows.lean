module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import TuranConvex.ManuscriptActualFiniteScaledCapCoefficientEstimate
public import TuranConvex.ManuscriptExpJointCoeffSmoothFibres
import TuranConvex.ManuscriptActualScaledCapBoundaryJetRowsPhysical

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace TuranConvex

/-- Actual scaled cap boundary derivative rows. Each pointwise jet is
the genuine jet of the same ambient phase-amplitude germ, and its
fixed coefficient is bounded by the actual scalar annular IBP.
The cap chart's smooth extension is used only off physical support. -/
public theorem manuscript_actual_scaled_cap_boundary_jet_rows
    (d m n : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j))
    (ε : ℝ) (hε : |ε|=1) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let U := ℝ × E × E
    let V := ℝ × E × E × ℝ × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∀ (q a : U → ℝ), (∀ j : ℕ, ContDiff ℝ j a) →
      ∀ b : ℝ, 0<b →
      (∀ (s : ℝ), |s|<b → ∀ θ w : E, ‖θ‖=1 →
        q (s,θ,w)=inner ℝ θ (X s w)/h s θ) →
      ∃ Φ : V → ℝ, ∃ W : ℝ × ℝ → ℝ, ∃ C : ℕ → ℕ → V → ℂ, ∃ δ>0,
        (∀ n : ℕ, ContDiff ℝ n Φ ∧ ContDiff ℝ n W) ∧
        (∀ j p n : ℕ, ContDiff ℝ n (C j p)) ∧
        (∀ R : ℝ, tsupport (fun w : ℝ => W (R,w))⊆Icc (1/2:ℝ) (9/8)) ∧
        (∀ R w : ℝ, |R*w|≤3/4 →
          W (R,w)=w^n/k (R*w)*manuscriptLatitudeCapMask (k (R*w))*
            manuscriptCapDyadicAnnularCutoff w) ∧
        (∀ j p N : ℕ, ∃ B≥0, ∀ s : ℝ, |s|<δ → ∀ θ η : E,
          ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ R : ℝ, 0<R → R≤2/3 → ∀ ν : ℝ, ν≠0 →
          ‖∫ w : ℝ, Complex.exp ((Complex.I*Complex.ofReal ν)*
              Complex.ofReal (Φ (s,θ,η,R,w))) *
              (Complex.ofReal (W (R,w))*C j p (s,θ,η,R,w))‖ ≤ B*min 1 ((|ν|⁻¹)^N)) ∧
        ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
          ∀ R : ℝ, 0<R → R≤2/3 → ∀ w : ℝ, |R*w|≤3/4 → ∀ (z : ℂ) (j : ℕ),
            let u := (ε*k (R*w)) • θ+(R*w) • η
            iteratedDeriv j (fun v : ℝ => Complex.exp (z*Complex.ofReal (q (v,θ,u)))*
              Complex.ofReal (a (v,θ,u))) s =
              Complex.exp (z*Complex.ofReal ε)*
                (Complex.exp ((z*Complex.ofReal (R^2))*Complex.ofReal (Φ (s,θ,η,R,w)))*
                  ∑ p ∈ Finset.range (j+1),
                    (z*Complex.ofReal (R^2))^p*C j p (s,θ,η,R,w)) := by
  exact manuscript_actual_scaled_cap_boundary_jet_rows_physical d m n P he ε hε

end TuranConvex
