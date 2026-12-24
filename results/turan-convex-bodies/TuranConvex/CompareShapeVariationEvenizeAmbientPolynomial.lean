module
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

public section
namespace TuranConvex

/-- Literal central symmetrization of an ambient polynomial, not interpolation
of antipodal values. -/
@[expose] noncomputable def compareShapeVariation_evenizeAmbientPolynomial
    {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (1/2 : ℝ) *
    (P + MvPolynomial.eval₂ MvPolynomial.C (fun i => -MvPolynomial.X i) P)

theorem compareShapeVariation_evenizeAmbientPolynomial_eval
    {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (compareShapeVariation_evenizeAmbientPolynomial P) =
      (MvPolynomial.eval x P + MvPolynomial.eval (fun i => -x i) P)/2 := by
  have heq : MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => -MvPolynomial.X i) P) = MvPolynomial.eval (fun i => -x i) P := by
    have hh := (MvPolynomial.eval_assoc (fun i => -MvPolynomial.X i) x P).symm
    have hfun : ((MvPolynomial.eval x : MvPolynomial (Fin d) ℝ → ℝ) ∘
        fun i => -MvPolynomial.X i) = (fun i => -x i) := by
      funext i
      change MvPolynomial.eval x (-MvPolynomial.X i) = -x i
      rw [map_neg, MvPolynomial.eval_X]
    rw [hfun] at hh
    exact hh
  rw [compareShapeVariation_evenizeAmbientPolynomial,map_mul,map_add,MvPolynomial.eval_C,heq]
  ring

end TuranConvex
