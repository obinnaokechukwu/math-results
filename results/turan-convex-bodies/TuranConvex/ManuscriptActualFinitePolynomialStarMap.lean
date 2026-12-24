module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import TuranConvex.ManuscriptActualGaussFrontierFromQuadraticGaps
import TuranConvex.ManuscriptStarChartFromFrontier

open Set Metric
open scoped BigOperators Topology

namespace TuranConvex

/-- The original full finite-polynomial family has one common-radius
actual same-body star map. The frontier map and the ambient gauge
coordinates are produced, rather than assumed as a chart interface. -/
public theorem manuscript_actual_finite_polynomial_star_map
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ (j : Fin m) (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) = MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let S := sphere (0:E) 1
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val ≤ h s θ.val}
    let T := fun (s : ℝ) (x : E) => ‖x‖ • X s (‖x‖⁻¹ • x)
    ∃ δ > 0, ∀ s : ℝ, |s| < δ →
      Set.BijOn (X s) S (frontier (K s)) ∧
      Function.Bijective (T s) ∧ T s 0 = 0 ∧
      (∀ x : E, gauge (K s) (T s x) = ‖x‖) ∧ T s '' closedBall (0:E) 1 = K s := by
  intro E S p G h X K T
  obtain ⟨δ,hδ,hBody⟩ := manuscript_actual_polynomial_support_family (d+1) m P he
  let e : E := EuclideanSpace.basisFun (Fin (d+1)) ℝ 0
  have heNorm : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin (d+1)) ℝ).norm_eq_one 0
  refine ⟨δ,hδ,?_⟩
  intro s hs
  obtain ⟨hC,hV,_,_,hLow,_,hSat,hGap,_⟩ := hBody s hs
  have hP (Q : MvPolynomial (Fin (d+1)) ℝ) :
      Continuous (fun x : E => MvPolynomial.eval x.ofLp Q) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using
        (continuous_const : Continuous (fun _ : E => a))
    | add Q U hQ hU =>
      have hAdd : (fun x : E => MvPolynomial.eval x.ofLp (Q + U)) =
          (fun x : E => MvPolynomial.eval x.ofLp Q) +
          (fun x : E => MvPolynomial.eval x.ofLp U) := by
        funext x
        change MvPolynomial.eval x.ofLp (Q + U) =
          MvPolynomial.eval x.ofLp Q + MvPolynomial.eval x.ofLp U
        exact map_add (MvPolynomial.eval x.ofLp) Q U
      rw [hAdd]
      exact hQ.add hU
    | mul_X Q i hQ =>
      have hCoord : Continuous (fun x : E => x.ofLp i) :=
        PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin (d+1) => ℝ) i
      have hMul : (fun x : E => MvPolynomial.eval x.ofLp (Q * MvPolynomial.X i)) =
          (fun x : E => MvPolynomial.eval x.ofLp Q) * (fun x : E => x.ofLp i) := by
        funext x
        change MvPolynomial.eval x.ofLp (Q * MvPolynomial.X i) =
          MvPolynomial.eval x.ofLp Q * x.ofLp i
        rw [map_mul, MvPolynomial.eval_X]
      rw [hMul]
      exact hQ.mul hCoord
  have hp (j : Fin m) : Continuous (p j) := hP (P j)
  have hh : Continuous (h s) :=
    continuous_const.add (continuous_finsetSum _ (fun j _ => continuous_const.mul (hp j)))
  have hg : Set.BijOn (X s) S (frontier (K s)) :=
    (manuscript_actual_gauss_frontier_from_quadratic_gaps e heNorm (h s) (X s) hh.continuousOn
      (1/2) (3/2) (div_pos zero_lt_one zero_lt_two)
      (div_nonneg (Nat.cast_nonneg 3) zero_le_two) (fun w => (hSat w).2.1) hGap).2.2
  have hn : K s ∈ 𝓝 (0:E) :=
    Filter.mem_of_superset (closedBall_mem_nhds (0:E) (div_pos zero_lt_one zero_lt_two : (0:ℝ)<1/2)) hLow
  obtain ⟨hb,hr,hi⟩ := manuscript_star_chart_from_frontier (K s) hC hV hn (X s) hg
  have h0 : T s 0 = 0 := by simp only [T,norm_zero,zero_smul]
  exact ⟨hg,hb,h0,hr,hi⟩

end TuranConvex
