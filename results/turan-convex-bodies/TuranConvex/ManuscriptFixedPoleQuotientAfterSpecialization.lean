module

public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
import TuranConvex.ManuscriptFixedTwoPoleQuotientSemantics
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace TuranConvex

/-- The chosen two-pole quotient over the actual joint parameter ring.
The quotient is computed before specialization; no condition is placed
on the parameter ring polynomial away from physical endpoints. -/
@[expose] public noncomputable def manuscriptFixedPoleQuotient
    {R : Type*} [CommRing R] (P : Polynomial R) : Polynomial R :=
  -(∑ j : Fin (P.natDegree+1), Polynomial.C (P.coeff j.val)*Polynomial.X^(j.val%2)*
    (∑ k ∈ Finset.range (j.val/2), (Polynomial.X : Polynomial R)^(2*k)))

public theorem manuscript_fixed_pole_quotient_after_specialization
    {R : Type*} [CommRing R] (P : Polynomial R) (a : R →+* ℝ) :
    let e := fun y : ℝ => (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom a)
    e 1 P=0 → e (-1) P=0 → ∀ y : ℝ,
      e y P=(1-y^2)*e y (manuscriptFixedPoleQuotient P) := by
  intro e h₁ hNeg
  let E := ∑ j : Fin (P.natDegree+1), if j.val%2=0 then P.coeff j.val else 0
  let O := ∑ j : Fin (P.natDegree+1), if j.val%2=0 then 0 else P.coeff j.val
  let Q := manuscriptFixedPoleQuotient P
  have hP : P=Polynomial.C E+Polynomial.X*Polynomial.C O+(1-(Polynomial.X : Polynomial R)^2)*Q := by
    calc
      _ = ∑ j : Fin (P.natDegree+1), Polynomial.C (P.coeff j.val) * (Polynomial.X : Polynomial R)^j.val := by
        calc
          P = ∑ j ∈ Finset.range (P.natDegree+1), Polynomial.C (P.coeff j) * (Polynomial.X : Polynomial R)^j :=
            P.as_sum_range_C_mul_X_pow
          _ = _ := (Fin.sum_univ_eq_sum_range (fun j : ℕ => Polynomial.C (P.coeff j) * (Polynomial.X : Polynomial R)^j) (P.natDegree+1)).symm
      _ = _ := manuscript_fixed_two_pole_quotient_semantics (P.natDegree+1) (fun j => P.coeff j.val)
  have hC (y : ℝ) (z : R) : e y (Polynomial.C z)=a z := by
    change ((Polynomial.C z).map a).eval y=a z
    rw [Polynomial.map_C,Polynomial.eval_C]
  have hX (y : ℝ) : e y Polynomial.X=y := by
    change ((Polynomial.X : Polynomial R).map a).eval y=y
    rw [Polynomial.map_X,Polynomial.eval_X]
  have hEq (y : ℝ) : e y P=a E+y*a O+(1-y^2)*e y Q := by
    have h := congrArg (e y) hP
    simpa only [map_add,map_mul,map_sub,map_one,map_pow,hC,hX] using h
  have hp : a E+a O=0 := by
    have h := hEq 1
    rw [h₁,one_mul,one_pow,sub_self,zero_mul,add_zero] at h
    exact h.symm
  have hm : a E-a O=0 := by
    have h := hEq (-1)
    rw [hNeg,neg_one_mul,neg_sq,one_pow,sub_self,zero_mul,add_zero] at h
    linarith only [h]
  have hE : a E=0 := by linarith only [hp,hm]
  have hO : a O=0 := by linarith only [hp,hm]
  intro y
  rw [hEq,hE,hO,mul_zero,add_zero,zero_add]

end TuranConvex
