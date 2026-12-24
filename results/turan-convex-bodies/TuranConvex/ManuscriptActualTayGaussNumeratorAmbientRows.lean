module

public import TuranConvex.ManuscriptActualPolynomialGaussNumeratorMonomials
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Literal ambient angular polynomial basis of the full
Gauss numerator, before the latitude substitution. This
retains both actual direction and actual normal variables;
the polynomial list is independent of the parameter. -/
public theorem manuscript_actual_tay_gauss_numerator_ambient_rows
    (d m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let R := MvPolynomial (Bool×Fin d) ℝ
    let p := fun j (x : E) => MvPolynomial.eval x.ofLp (P j)
    let G := fun j => compareShapeVariation_polynomialTangentGradient d (P j)
    let Y := fun j (x : E) => p j x • x+G j x
    let X := fun (s : ℝ) (w : E) => w+∑ j : Fin m,s^(j.val+1) • Y j w
    let ev := fun (θ w : E) => MvPolynomial.eval
      (fun i : Bool×Fin d => if i.1 then w.ofLp i.2 else θ.ofLp i.2)
    ∃ L : R, ∃ B : Fin m → R,
      (∀ θ w : E, ev θ w L=inner ℝ θ w) ∧
      (∀ j θ w, ev θ w (B j)=inner ℝ θ (Y j w)) ∧
      ∀ s : ℝ, ∀ θ w : E, inner ℝ θ (X s w)=
        ev θ w L+∑ j : Fin m,s^(j.val+1)*ev θ w (B j) := by
  intro E R p G Y X ev
  classical
  let I := Unit ⊕ (Bool×Fin d)
  let L : R := ∑ i : Fin d,
    MvPolynomial.X (false,i)*MvPolynomial.X (true,i)
  have hL (θ w : E) : ev θ w L=inner ℝ θ w := by
    change MvPolynomial.eval _ (∑ i : Fin d,
      MvPolynomial.X (false,i)*MvPolynomial.X (true,i))=_
    rw [map_sum,PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,MvPolynomial.eval_X,Real.inner_apply]
    simp
  have hN (j : Fin m) := manuscript_actual_polynomial_gauss_numerator_monomials d (P j)
  choose N hN using hN
  let cs : I → R := fun i => match i with
    | .inl _ => 1
    | .inr i => MvPolynomial.X i
  let B := fun j : Fin m => MvPolynomial.eval₂Hom MvPolynomial.C cs (N j)-L
  have hB (j : Fin m) (θ w : E) : ev θ w (B j)=inner ℝ θ (Y j w) := by
    let coord : I → ℝ := fun i => match i with
      | .inl _ => 1
      | .inr (false,i) => θ.ofLp i
      | .inr (true,i) => w.ofLp i
    have hv : (fun i => ev θ w (cs i))=coord := by
      funext i
      rcases i with _ | ⟨b,i⟩
      · exact (ev θ w).map_one
      · cases b <;> simp [ev,cs,coord,MvPolynomial.eval_X]
    have hC : (ev θ w).comp MvPolynomial.C=RingHom.id ℝ := by
      apply RingHom.ext
      intro t
      exact MvPolynomial.eval_C t
    have hEval : ev θ w (MvPolynomial.eval₂Hom MvPolynomial.C cs (N j)) =
        MvPolynomial.eval coord (N j) := by
      have H := MvPolynomial.map_eval₂Hom MvPolynomial.C cs (ev θ w) (N j)
      rw [hC,hv] at H
      exact H
    have hNum : MvPolynomial.eval coord (N j)=inner ℝ (w+Y j w) θ := by
      have H := hN j 1 θ w
      change MvPolynomial.eval coord (N j)=
        inner ℝ ((1+(1:ℝ)*p j w) • w+(1:ℝ) • G j w) θ at H
      rw [one_mul,one_smul,add_smul,one_smul,add_assoc] at H
      exact H
    change ev θ w (MvPolynomial.eval₂Hom MvPolynomial.C cs (N j)-L)=_
    rw [map_sub,hEval,hNum,hL,← real_inner_comm (w+Y j w) θ,inner_add_right]
    ring
  refine ⟨L,B,hL,hB,?_⟩
  intro s θ w
  simp only [X,inner_add_right,inner_sum,real_inner_smul_right,hL,hB]

end TuranConvex
