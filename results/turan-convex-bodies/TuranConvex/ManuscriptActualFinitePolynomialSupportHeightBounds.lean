module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TuranConvex.ManuscriptActualPolynomialSupportFamily
import Mathlib.Tactic.NormNum

open Set Metric
open scoped BigOperators
namespace TuranConvex

/-- The literal full finite polynomial support height has the
actual uniform half/2 bounds on both signs of the original path.
The lower bound comes from the included half ball, and the upper
bound from the same attained physical support point. -/
public theorem manuscript_actual_finite_polynomial_support_height_bounds
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (he : ∀ j (z : Fin d → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin d)
    let h := fun (s : ℝ) (x : E) =>
      1+∑ j : Fin m, s^(j.val+1)*MvPolynomial.eval x.ofLp (P j)
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ : E, ‖θ‖=1 →
      (1/2:ℝ)≤h s θ ∧ h s θ≤2 := by
  intro E h
  obtain ⟨δ,hδ,hK⟩ := manuscript_actual_polynomial_support_family d m P he
  refine ⟨δ,hδ,?_⟩
  intro s hs θ hθ
  let w : sphere (0:E) 1 := ⟨θ,mem_sphere_zero_iff_norm.mpr hθ⟩
  obtain ⟨_,_,_,_,hHalf,hTwo,hSupport,_,_⟩ := hK s hs
  have hHalfPoint : (1/2:ℝ) • θ ∈ closedBall (0:E) (1/2) := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num),
      hθ,mul_one]
  have hLow := hHalf hHalfPoint w
  change inner ℝ ((1/2:ℝ) • θ) θ≤h s θ at hLow
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hθ,one_pow,mul_one] at hLow
  obtain ⟨hX,hEq,_⟩ := hSupport w
  have hNorm := mem_closedBall_zero_iff.mp (hTwo hX)
  let x : E := θ+∑ j : Fin m, s^(j.val+1) •
    (MvPolynomial.eval θ.ofLp (P j) • θ+
      compareShapeVariation_polynomialTangentGradient d (P j) θ)
  have hEq' : inner ℝ x θ = h s θ := hEq
  have hNorm' : ‖x‖ ≤ 2 := hNorm
  refine ⟨hLow,?_⟩
  calc
    h s θ = inner ℝ x θ := hEq'.symm
    _ ≤ ‖x‖ * ‖θ‖ := real_inner_le_norm x θ
    _ = ‖x‖ := by rw [hθ,mul_one]
    _ ≤ 2 := hNorm'

end TuranConvex
