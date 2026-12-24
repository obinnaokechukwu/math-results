module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
import TuranConvex.ManuscriptActualFinitePolynomialPathPhase
import TuranConvex.ManuscriptActualGaussPhaseJointParameterLatitudeFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- The actual full finite-family cap phase, divided by the scale R²
after its exact signed pole value has been removed. The one fixed
tuple of angular coordinate polynomials works for every direction
and every R, including R=0. -/
public theorem manuscript_actual_finite_normalized_cap_phase_defect
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ)
    (he : ∀ j (x : Fin d → ℝ), MvPolynomial.eval (fun i => -x i) (P j)=MvPolynomial.eval x (P j)) :
    let E := EuclideanSpace ℝ (Fin d)
    let R := MvPolynomial (Bool × Fin d) ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (x : E) => x+∑ j : Fin m, s^(j.val+1) • Y j x
    let h := fun (s : ℝ) (x : E) => 1+∑ j : Fin m, s^(j.val+1)*p j x
    let vals := fun (θ η : E) (j : Bool × Fin d) => if j.1 then η.ofLp j.2 else θ.ofLp j.2
    let e := fun (θ η : E) (y z : ℝ) => (Polynomial.evalRingHom z).comp
      (Polynomial.mapRingHom ((Polynomial.evalRingHom y).comp
        (Polynomial.mapRingHom (MvPolynomial.eval (vals θ η)))))
    ∃ B : Fin m → Polynomial (Polynomial R),
      ∀ (θ η : E), ‖θ‖=1 → inner ℝ θ η=0 →
      ∀ (s ε R₀ w : ℝ), |ε|=1 → |R₀*w|≤1 → h s θ≠0 →
        let z := R₀*w
        let k := Real.sqrt (1-z^2)
        let y := ε*k
        let u := y • θ+z • η
        inner ℝ θ (X s u)/h s θ =
          ε+R₀^2*(w^2*((-ε/(1+k))+
            (∑ j : Fin m, s^(j.val+1)*e θ η y z (B j))/h s θ)) := by
  classical
  intro E R p G Y X h vals e
  have hEach (j : Fin m) : ∃ P₀ : Polynomial (Polynomial R),
    ∀ θ η : E, ‖θ‖=1 → inner ℝ θ η=0 → ∀ y z : ℝ, z^2=1-y^2 →
      inner ℝ θ (Y j (y • θ+z • η))-p j θ*y=(1-y^2)*e θ η y z P₀ :=
    manuscript_actual_gauss_phase_joint_parameter_latitude_factor d (P j) (he j)
  choose B hB using hEach
  refine ⟨B,?_⟩
  intro θ η hθ hη s ε R₀ w hε hRw hH z k y u
  have hz₂ : z^2≤1 := by
    have hzAbs : |z|≤1 := hRw
    have hh := pow_le_pow_left₀ (abs_nonneg z) hzAbs 2
    rwa [sq_abs,one_pow] at hh
  have hk₂ : k^2=1-z^2 := Real.sq_sqrt (sub_nonneg.mpr hz₂)
  have hε₂ : ε^2=1 := by rw [← sq_abs,hε,one_pow]
  have hy₂ : z^2=1-y^2 := by
    change z^2=1-(ε*k)^2
    have hEk : (ε*k)^2=k^2 := by rw [mul_pow,hε₂,one_mul]
    rw [hEk,hk₂,sub_sub_cancel]
  have hyAx : inner ℝ θ u=y := by
    change inner ℝ θ (y • θ+z • η)=y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hθ,one_pow,hη,mul_one,mul_zero,add_zero]
  have hΦ := (manuscript_actual_finite_polynomial_path_phase d m P he).1 s θ u hH
  change inner ℝ θ (X s u)/h s θ = inner ℝ θ u+
    (∑ j : Fin m, s^(j.val+1)*(inner ℝ θ (Y j u)-p j θ*inner ℝ θ u))/h s θ at hΦ
  rw [hyAx] at hΦ
  have hS : (∑ j : Fin m, s^(j.val+1)*(inner ℝ θ (Y j u)-p j θ*y)) =
      z^2*(∑ j : Fin m, s^(j.val+1)*e θ η y z (B j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change s^(j.val+1)*(inner ℝ θ (Y j (y • θ+z • η))-p j θ*y) = _
    rw [hB j θ η hθ hη y z hy₂,← hy₂]
    ring
  have hK1 : 1+k≠0 := (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)).ne'
  have hE : y=ε+z^2*(-ε/(1+k)) := by
    change ε*k=ε+z^2*(-ε/(1+k))
    field_simp [hK1]
    calc
      _ = ε*(k+k^2) := by ring
      _ = _ := by rw [hk₂]; ring
  rw [hΦ,hS]
  have hExpand := congrArg (fun y₀ : ℝ => y₀ +
    z^2*(∑ j : Fin m, s^(j.val+1)*e θ η y z (B j))/h s θ) hE
  rw [hExpand]
  change _=ε+R₀^2*(w^2*((-ε/(1+k))+
    (∑ j : Fin m, s^(j.val+1)*e θ η y z (B j))/h s θ))
  dsimp only [z]
  ring

end TuranConvex
