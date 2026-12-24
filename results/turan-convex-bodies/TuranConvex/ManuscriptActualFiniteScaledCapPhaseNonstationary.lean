module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TuranConvex.ManuscriptActualFiniteScaledCapPhaseJointSmooth
import TuranConvex.ManuscriptActualFinitePolynomialLatitudePhaseDerivativeBounds
import TuranConvex.ManuscriptActualFinitePolynomialSupportHeightBounds
import TuranConvex.ManuscriptScaledCapPhaseDerivativeTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped BigOperators Topology ContDiff
namespace TuranConvex

/-- The actual smooth rescaled phase has a uniform derivative bound
on the closed real annular support, for either signed pole. In
particular the inverse derivative used for IBP is genuine there.
Zero radius occurs only in the compact control set, not in this
derivative transport. -/
public theorem manuscript_actual_finite_scaled_cap_phase_nonstationary
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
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
    ∃ Φ : V → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) ∧ ∃ δ>0, ∀ s : ℝ, |s|<δ →
      ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      ∀ R : ℝ, 0<R → R≤2/3 →
      (∀ w : ℝ, |R*w|≤4/5 →
        inner ℝ θ (X s ((ε*k (R*w)) • θ+(R*w) • η))/h s θ=
          ε+R^2*Φ (s,θ,η,R,w)) ∧
      ∀ w ∈ Icc (1/2:ℝ) (9/8), (1/8:ℝ)≤|deriv (fun u => Φ (s,θ,η,R,u)) w| := by
  intro E V p G h X k
  obtain ⟨Φ,hΦ,hExact⟩ := manuscript_actual_finite_scaled_cap_phase_joint_smooth (d+1) m P he ε hε
  obtain ⟨a,ha,hH⟩ := manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  obtain ⟨b,hb,hD⟩ := manuscript_actual_finite_polynomial_latitude_phase_derivative_bounds d m P he
  refine ⟨Φ,hΦ,min a b,lt_min ha hb,?_⟩
  intro s hs θ η hθ hη ho R hR hR₂
  have hHeight := (hH s (hs.trans_le (min_le_left _ _)) θ hθ).1
  have hDer := (hD s (hs.trans_le (min_le_right _ _)) θ η hθ hη ho).2
  let q := fun r : ℝ => inner ℝ θ (X s ((ε*k r) • θ+r • η))/h s θ
  let φ := fun w : ℝ => Φ (s,θ,η,R,w)
  have hEq (w : ℝ) (hw : |R*w|≤4/5) : q (R*w)=ε+R^2*φ w :=
    hExact s θ η R w hθ ho hw hHeight
  refine ⟨hEq,?_⟩
  intro w hw
  have hW : 0<w := (show (0:ℝ)<1/2 by norm_num).trans_le hw.1
  have hRW : 0<R*w := mul_pos hR hW
  have hScale : R*w≤3/4 := by
    calc
      _ ≤ (2/3:ℝ)*(9/8) :=
        mul_le_mul hR₂ hw.2 hW.le (by norm_num)
      _ = _ := by norm_num
  have hMargin : |R*w|<4/5 := by rw [abs_of_pos hRW]; linarith only [hScale]
  have hr : R*w<1 := by linarith only [hScale]
  have hBound : (R*w)/4≤|deriv q (R*w)| := hDer ε (R*w) hε hRW hr
  have hNonzero : deriv q (R*w)≠0 := by
    intro hz
    rw [hz,abs_zero] at hBound
    linarith only [hBound,hRW]
  have hDerivAt : HasDerivAt q (deriv q (R*w)) (R*w) :=
    (differentiableAt_of_deriv_ne_zero hNonzero).hasDerivAt
  have hOpen : ∀ᶠ u in 𝓝 w, |R*u|<4/5 :=
    ((continuous_const.mul continuous_id).abs.continuousAt.tendsto).eventually
      (gt_mem_nhds hMargin)
  have hLocal : (fun x : ℝ => q (R*x)) =ᶠ[𝓝 w] fun x => ε+R^2*φ x :=
    hOpen.mono (fun x hx => hEq x hx.le)
  have hh := manuscript_scaled_cap_phase_derivative_transport q φ R w ε
    (deriv q (R*w)) hR hDerivAt hBound hLocal
  change (1/8:ℝ)≤|deriv φ w|
  rw [hh.1.deriv]
  exact (show (1/8:ℝ)≤w/4 by linarith only [hw.1]).trans hh.2

end TuranConvex
