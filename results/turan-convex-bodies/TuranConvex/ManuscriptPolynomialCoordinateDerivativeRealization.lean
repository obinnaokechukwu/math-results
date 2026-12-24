module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace TuranConvex

/-- An ordinary coordinate polynomial's genuine directional derivative is
again an actual finite coordinate polynomial. This supplies an exact
coefficient owner for the ambient Hessian in the Gauss determinant,
without a formal-calculus import not present in the shared stock. -/
public theorem manuscript_polynomial_coordinate_derivative_realization
    (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (v : Fin d → ℝ) :
    ∃ Q : MvPolynomial (Fin d) ℝ, ∀ x : Fin d → ℝ,
      HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) P)
        (MvPolynomial.eval x Q) 0 := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,fun x => ?_⟩
    simpa only [MvPolynomial.eval_C,map_zero] using hasDerivAt_const (0:ℝ) r
  | add P Q hP hQ =>
    obtain ⟨D,hD⟩ := hP
    obtain ⟨F,hF⟩ := hQ
    refine ⟨D+F,fun x => ?_⟩
    have hFun : (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) (P+Q)) =
        (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) P) +
        (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) Q) := by
      funext t
      change MvPolynomial.eval (fun i => x i+t*v i) (P+Q) =
        MvPolynomial.eval (fun i => x i+t*v i) P +
        MvPolynomial.eval (fun i => x i+t*v i) Q
      exact map_add (MvPolynomial.eval (fun i => x i+t*v i)) P Q
    have hVal : MvPolynomial.eval x (D+F) = MvPolynomial.eval x D + MvPolynomial.eval x F :=
      map_add (MvPolynomial.eval x) D F
    rw [hFun,hVal]
    rw [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.toSpanSingleton_add]
    exact HasFDerivAt.add (HasDerivAt.hasFDerivAt (hD x)) (HasDerivAt.hasFDerivAt (hF x))
  | mul_X P j hP =>
    obtain ⟨D,hD⟩ := hP
    refine ⟨D*MvPolynomial.X j + P*MvPolynomial.C (v j),fun x => ?_⟩
    have hX : HasDerivAt (fun t : ℝ => x j+t*v j) (v j) 0 :=
      (hasDerivAt_mul_const (x := (0:ℝ)) (v j)).const_add (x j)
    have hx : (fun i : Fin d => x i+(0:ℝ)*v i) = x := by
      funext i
      rw [zero_mul,add_zero]
    have hFun : (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) (P*MvPolynomial.X j)) =
        (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*v i) P) *
        (fun t : ℝ => x j+t*v j) := by
      funext t
      change MvPolynomial.eval (fun i => x i+t*v i) (P*MvPolynomial.X j) =
        MvPolynomial.eval (fun i => x i+t*v i) P * (x j+t*v j)
      rw [map_mul,MvPolynomial.eval_X]
    have hVal : MvPolynomial.eval x (D*MvPolynomial.X j + P*MvPolynomial.C (v j)) =
        MvPolynomial.eval x D * (x j+(0:ℝ)*v j) +
        MvPolynomial.eval (fun i => x i+(0:ℝ)*v i) P * v j := by
      rw [hx,map_add,map_mul,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,zero_mul,add_zero]
    rw [hFun,hVal]
    exact (hD x).mul hX

end TuranConvex
