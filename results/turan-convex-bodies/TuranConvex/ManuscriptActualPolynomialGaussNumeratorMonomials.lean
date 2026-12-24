module

public import TuranConvex.CompareShapeVariationPolynomialOrbitDerivativeWedge
public import Mathlib.Algebra.MvPolynomial.Rename
import TuranConvex.CompareShapeVariationEuclideanPolynomialContDiff
import TuranConvex.ManuscriptPolynomialCoordinateDerivativeRealization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open scoped BigOperators ContDiff

namespace TuranConvex

/-- The original Gauss numerator is genuinely polynomial, jointly in
the deformation parameter, direction and boundary normal. Its coefficients
are built from actual coordinate derivatives, not a formal automaton or
an assumed coefficient representation. -/
public theorem manuscript_actual_polynomial_gauss_numerator_monomials
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let I := Unit ⊕ (Bool × Fin d)
    let p := fun x : E => MvPolynomial.eval x.ofLp P
    let G := compareShapeVariation_polynomialTangentGradient d P
    let X := fun (s : ℝ) (x : E) => (1+s*p x) • x+s • G x
    let a := fun (s : ℝ) (θ x : E) (i : I) => match i with
      | .inl _ => s
      | .inr (false,j) => θ.ofLp j
      | .inr (true,j) => x.ofLp j
    ∃ N : MvPolynomial I ℝ, ∀ s : ℝ, ∀ θ x : E,
      MvPolynomial.eval (a s θ x) N = inner ℝ (X s x) θ := by
  classical
  intro E I p G X a
  let e := fun i : Fin d => EuclideanSpace.single i (1:ℝ)
  have hDer : ∀ i : Fin d, ∃ D : MvPolynomial (Fin d) ℝ, ∀ x : E,
      MvPolynomial.eval x.ofLp D = fderiv ℝ p x (e i) := by
    intro i
    obtain ⟨D,hD⟩ := manuscript_polynomial_coordinate_derivative_realization d P (e i).ofLp
    refine ⟨D,?_⟩
    intro x
    have hX : HasDerivAt (fun t : ℝ => x+t • e i) (e i) 0 := by
      have hLine : HasDerivAt (fun t : ℝ => t • e i) (e i) 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (e i)
      rw [hasDerivAt_iff_hasFDerivAt]
      exact (hasFDerivAt_const_add_iff x).2 (HasDerivAt.hasFDerivAt hLine)
    have hp : HasFDerivAt p (fderiv ℝ p x) x :=
      ((compareShapeVariation_euclideanPolynomial_contDiff d P).differentiable one_ne_zero x).hasFDerivAt
    have hPoint : HasFDerivAt p (fderiv ℝ p x) ((fun t : ℝ => x+t • e i) 0) := by
      simpa only [zero_smul,add_zero] using hp
    have hh : HasDerivAt (fun t : ℝ => p (x+t • e i)) (fderiv ℝ p x (e i)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (f := fun t : ℝ => x + t • e i) (l := p) hPoint hX
    have hF : (fun t : ℝ => p (x+t • e i)) =
        fun t => MvPolynomial.eval (fun j => x.ofLp j + t*(e i).ofLp j) P := by
      funext t
      change MvPolynomial.eval (x+t • e i).ofLp P = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      rfl
    rw [hF] at hh
    exact (hD x.ofLp).unique hh
  choose D hD using hDer
  let k : Fin d → I := fun i => .inr (true,i)
  let t : MvPolynomial I ℝ := MvPolynomial.X (.inl ())
  let u : Fin d → MvPolynomial I ℝ := fun i => MvPolynomial.X (.inr (false,i))
  let z : Fin d → MvPolynomial I ℝ := fun i => MvPolynomial.X (k i)
  let p' := MvPolynomial.rename k P
  let g' := fun i => MvPolynomial.rename k (D i)
  let b := ∑ i : Fin d, g' i * z i
  let N := ∑ i : Fin d, ((1+t*p')*z i+t*(g' i-b*z i))*u i
  refine ⟨N,?_⟩
  intro s θ x
  let g := (WithLp.toLp 2 (fun i => fderiv ℝ p x (e i)) : E)
  have hA : (a s θ x) ∘ k = x.ofLp := rfl
  have hg (i : Fin d) : MvPolynomial.eval (a s θ x) (g' i) = g.ofLp i := by
    change MvPolynomial.eval (a s θ x) (MvPolynomial.rename k (D i)) = _
    rw [MvPolynomial.eval_rename,hA,hD]
  have hp' : MvPolynomial.eval (a s θ x) p' = p x := by
    change MvPolynomial.eval (a s θ x) (MvPolynomial.rename k P) = _
    rw [MvPolynomial.eval_rename,hA]
  have hb : MvPolynomial.eval (a s θ x) b = inner ℝ g x := by
    change MvPolynomial.eval (a s θ x) (∑ i : Fin d, g' i * z i) = inner ℝ g x
    rw [map_sum,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,hg]
    change g.ofLp i * MvPolynomial.eval (a s θ x) (MvPolynomial.X (k i)) = _
    rw [MvPolynomial.eval_X,Real.inner_apply]
  change MvPolynomial.eval (a s θ x)
    (∑ i : Fin d, ((1+t*p')*z i+t*(g' i-b*z i))*u i) = inner ℝ (X s x) θ
  rw [map_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add,map_mul,map_sub,map_one,hp',hb,hg,t,u,z,MvPolynomial.eval_X,Real.inner_apply]
  change ((1+s*p x)*x.ofLp i+s*(g.ofLp i-inner ℝ g x*x.ofLp i))*θ.ofLp i =
    (X s x).ofLp i * θ.ofLp i
  rfl

end TuranConvex
