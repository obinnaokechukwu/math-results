module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFiniteCentralPhaseJointSmooth
import TuranConvex.ManuscriptActualFinitePolynomialLatitudePhaseDerivativeBounds
import TuranConvex.ManuscriptActualFinitePolynomialSupportHeightBounds
import Mathlib.Tactic.NormNum

open Filter
open scoped BigOperators Topology ContDiff
namespace TuranConvex

/-- Actual central phase, locally exact beyond the fixed cutoff
support and with true scalar derivative at least one quarter on
that entire closed support. -/
public theorem manuscript_actual_finite_central_phase_nonstationary
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let V := ℝ × E × E × ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∃ Φ : V → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      (∀ y : ℝ, |y|≤9/10 →
        Φ (s,θ,η,y)=inner ℝ θ (X s (y • θ+k y • η))/h s θ) ∧
      ∀ y : ℝ, |y|≤7/8 → (1/4:ℝ)≤deriv (fun u => Φ (s,θ,η,u)) y := by
  intro E V p G h X k
  obtain ⟨Φ,hΦ,hExact⟩ := manuscript_actual_finite_central_phase_joint_smooth (d+1) m P
  obtain ⟨a,ha,hH⟩ := manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  obtain ⟨b,hb,hD⟩ := manuscript_actual_finite_polynomial_latitude_phase_derivative_bounds d m P he
  refine ⟨Φ,hΦ,min a b,lt_min ha hb,?_⟩
  intro s hs θ η hθ hη ho
  have hHeight := (hH s (hs.trans_le (min_le_left _ _)) θ hθ).1
  let q := fun y : ℝ => inner ℝ θ (X s (y • θ+k y • η))/h s θ
  let φ := fun y : ℝ => Φ (s,θ,η,y)
  have hEq (y : ℝ) (hy : |y|≤9/10) : φ y=q y := hExact s θ η y hy hHeight
  refine ⟨hEq,?_⟩
  intro y hy
  have hm : |y|<9/10 := hy.trans_lt (by norm_num)
  have hcont : Tendsto (fun u : ℝ => |u|) (𝓝 y) (𝓝 |y|) :=
    (continuous_abs.continuousAt : ContinuousAt (fun u : ℝ => |u|) y).tendsto
  have ho' : ∀ᶠ u in 𝓝 y, |u|<9/10 :=
    hcont.eventually (gt_mem_nhds hm)
  have hLocal : φ =ᶠ[𝓝 y] q := ho'.mono (fun u hu => hEq u hu.le)
  change (1/4:ℝ)≤deriv φ y
  rw [hLocal.deriv_eq]
  exact (hD s (hs.trans_le (min_le_right _ _)) θ η hθ hη ho).1 y
    (hm.trans (by norm_num))

end TuranConvex
