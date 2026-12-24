module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped ContDiff BigOperators
namespace TuranConvex

private theorem mvPolynomial_eval_smooth_coordinates
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞ω) (v : E → ι → ℝ)
    (hv : ∀ j, ContDiff ℝ n (fun x => v x j)) (P : MvPolynomial ι ℝ) :
    ContDiff ℝ n (fun x => MvPolynomial.eval (v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using
      (contDiff_const : ContDiff ℝ n (fun _ : E => r))
  | add P Q hP hQ =>
      have hEval :
          (fun x : E => MvPolynomial.eval (v x) (P+Q)) =
            (fun x : E => MvPolynomial.eval (v x) P) +
            (fun x : E => MvPolynomial.eval (v x) Q) := by
        funext x
        change MvPolynomial.eval (v x) (P+Q) =
          MvPolynomial.eval (v x) P + MvPolynomial.eval (v x) Q
        exact (MvPolynomial.eval (v x)).map_add P Q
      rw [hEval]
      exact hP.add hQ
  | mul_X P j hP =>
      have hEval :
          (fun x : E => MvPolynomial.eval (v x) (P*MvPolynomial.X j)) =
            (fun x : E => MvPolynomial.eval (v x) P) *
            (fun x : E => v x j) := by
        funext x
        change MvPolynomial.eval (v x) (P*MvPolynomial.X j) =
          MvPolynomial.eval (v x) P * v x j
        rw [map_mul,MvPolynomial.eval_X]
      rw [hEval]
      exact hP.mul (hv j)

private theorem polynomial_eval_smooth_varying_coefficients
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CommSemiring R]
    (n : ℕ∞ω) (v : E → R →+* ℝ) (z : E → ℝ) (hz : ContDiff ℝ n z)
    (P : Polynomial R) (hC : ∀ j, ContDiff ℝ n (fun x => v x (P.coeff j))) :
    ContDiff ℝ n (fun x => ((P.map (v x)).eval (z x))) := by
  have eq : (fun x => ((P.map (v x)).eval (z x))) =
      fun x => ∑ j ∈ Finset.range (P.natDegree+1), v x (P.coeff j)*z x^j := by
    funext x
    let ev := (Polynomial.evalRingHom (z x)).comp (Polynomial.mapRingHom (v x))
    change ev P = _
    have h := congrArg ev P.as_sum_range_C_mul_X_pow
    have hC₀ (t : R) : ev (Polynomial.C t)=v x t := by
      change ((Polynomial.C t).map (v x)).eval (z x)=_
      rw [Polynomial.map_C,Polynomial.eval_C]
    have hZ : ev Polynomial.X=z x := by
      change ((Polynomial.X : Polynomial R).map (v x)).eval (z x)=_
      rw [Polynomial.map_X,Polynomial.eval_X]
    simpa only [map_sum,map_mul,map_pow,hC₀,hZ] using h
  rw [eq]
  exact ContDiff.sum (fun j _ => (hC j).mul (hz.pow j))

/-- Joint evaluation of the actual fixed ambient/axial/transverse
polynomial is smooth in all its smooth coordinate inputs. This is
used at zero annulus scale, not only after fixing each direction. -/
public theorem manuscript_actual_joint_latitude_polynomial_eval_contDiff
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞ω) (v : E → ι → ℝ) (y z : E → ℝ)
    (hv : ∀ j, ContDiff ℝ n (fun x => v x j))
    (hy : ContDiff ℝ n y) (hz : ContDiff ℝ n z)
    (P : Polynomial (Polynomial (MvPolynomial ι ℝ))) :
    ContDiff ℝ n (fun x => ((P.map ((Polynomial.evalRingHom (y x)).comp
      (Polynomial.mapRingHom (MvPolynomial.eval (v x))))).eval (z x))) := by
  apply polynomial_eval_smooth_varying_coefficients n _ z hz P
  intro j
  exact polynomial_eval_smooth_varying_coefficients n
    (fun x => MvPolynomial.eval (v x)) y hy (P.coeff j)
    (fun k => mvPolynomial_eval_smooth_coordinates n v hv ((P.coeff j).coeff k))

end TuranConvex
