module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptActualFinitePolynomialNormalCoercivity
import TuranConvex.ManuscriptActualFinitePolynomialSupportHeightBounds
import TuranConvex.ManuscriptActualLatitudeTwoFrame
import TuranConvex.ManuscriptActualLatitudePhaseDerivativeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- Actual derivative lower bounds for both polar caps and the central
latitude of one full finite polynomial path. The same local radius
serves all observation directions and every transverse direction. -/
public theorem manuscript_actual_finite_polynomial_latitude_phase_derivative_bounds
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin (d+1)) ℝ)
    (he : ∀ j (z : Fin (d+1) → ℝ), MvPolynomial.eval (fun i => -z i) (P j) =
      MvPolynomial.eval z (P j)) :
    let E := EuclideanSpace ℝ (Fin (d+1))
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient (d+1) (P j)
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • (p j x • x+G j x)
    let k := fun r : ℝ => Real.sqrt (1-r^2)
    ∃ δ>0, ∀ s : ℝ, |s|<δ → ∀ θ η : E, ‖θ‖=1 → ‖η‖=1 → inner ℝ θ η=0 →
      (∀ y : ℝ, |y|<1 →
        (1/4:ℝ)≤deriv (fun u : ℝ => inner ℝ θ (X s (u • θ+k u • η))/h s θ) y) ∧
      (∀ ε r : ℝ, |ε|=1 → 0<r → r<1 →
        r/4≤|deriv (fun u : ℝ => inner ℝ θ (X s ((ε*k u) • θ+u • η))/h s θ) r|) := by
  intro E p G h X k
  obtain ⟨a,ha,hS⟩ := manuscript_actual_finite_polynomial_support_height_bounds (d+1) m P he
  obtain ⟨b,hb,hD⟩ := manuscript_actual_finite_polynomial_normal_coercivity d m P
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs θ η hθ hη ho
  obtain ⟨hHalf,hTwo⟩ := hS s (hs.trans_le (min_le_left _ _)) θ hθ
  have hPos : 0<h s θ := (div_pos zero_lt_one zero_lt_two : (0:ℝ)<1/2).trans_le hHalf
  have hSq (r : ℝ) (hr : |r|<1) : (k r)^2=1-r^2 := by
    apply Real.sq_sqrt
    have hh := (pow_le_pow_left₀ (abs_nonneg r) hr.le 2)
    rw [sq_abs,one_pow] at hh
    exact sub_nonneg.mpr hh
  have hLocal (a c : ℝ) (hAC : a^2+c^2=1) :
      let u := a • θ+c • η
      let v := c • θ+(-a) • η
      ∃ A : E →L[ℝ] E, HasFDerivAt (X s) A u ∧ inner ℝ u (A v)=0 ∧
        (1/2:ℝ) ≤ inner ℝ v (A v) := by
    intro u v
    have H := manuscript_actual_latitude_two_frame θ η hθ hη ho a c hAC
    obtain ⟨hX,hRow,hCo⟩ := hD s (hs.trans_le (min_le_right _ _)) u H.1
    refine ⟨_,hX,hRow v H.2.2.1,?_⟩
    have h := hCo v
    change (1/2:ℝ)*‖v‖^2≤_ at h
    rw [show ‖v‖=1 from H.2.1,one_pow,mul_one] at h
    exact h
  constructor
  · intro y hy
    have hAC : y^2+(k y)^2=1 := by rw [hSq y hy]; ring
    obtain ⟨A,hX,hRow,hCo⟩ := hLocal y (k y) hAC
    have hh := manuscript_actual_latitude_central_phase_derivative_row
      (X s) θ η hθ hη ho y (h s θ) hy hPos hTwo A hX hRow hCo
    rw [hh.1.deriv]
    exact hh.2
  · intro ε r hε hr hr1
    have hr' : |r|<1 := by rwa [abs_of_pos hr]
    have hε₂ : ε^2=1 := by rw [← sq_abs,hε,one_pow]
    have hAC : (ε*k r)^2+r^2=1 := by rw [mul_pow,hε₂,one_mul,hSq r hr']; ring
    obtain ⟨A,hX,hRow,hCo⟩ := hLocal (ε*k r) r hAC
    have hh := manuscript_actual_latitude_cap_phase_derivative_row
      (X s) θ η hθ hη ho ε r (h s θ) hε hr hr1 hPos hTwo A hX hRow hCo
    rw [hh.1.deriv]
    exact hh.2

end TuranConvex
