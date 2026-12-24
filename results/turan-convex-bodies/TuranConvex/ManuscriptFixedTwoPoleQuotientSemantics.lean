module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Explicit fixed linear quotient by the two-pole factor. Its
coefficient formula is valid over the genuine joint coefficient ring:
substituting angular parameters never selects a new quotient. This
is used to preserve joint smoothness on the scaled annulus at R=0. -/
public theorem manuscript_fixed_two_pole_quotient_semantics
    {R : Type*} [CommRing R] (N : ℕ) (a : Fin N → R) :
    let Y := (Polynomial.X : Polynomial R)
    let E := ∑ j : Fin N, if j.val%2=0 then a j else 0
    let O := ∑ j : Fin N, if j.val%2=0 then 0 else a j
    let Q := -(∑ j : Fin N, Polynomial.C (a j)*Y^(j.val%2)*
      (∑ k ∈ Finset.range (j.val/2), Y^(2*k)))
    (∑ j : Fin N, Polynomial.C (a j)*Y^j.val) =
      Polynomial.C E+Y*Polynomial.C O+(1-Y^2)*Q := by
  intro Y E O Q
  let C := Polynomial.C (R := R)
  let V := fun k : ℕ => ∑ i ∈ Finset.range k, Y^(2*i)
  have hG (k : ℕ) : Y^(2*k)=1+(Y^2-1)*V k := by
    induction k with
    | zero => simp only [pow_zero,V,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    | succ k hk =>
      have hPow : Y^(2*(k+1))=Y^(2*k)*Y^2 := by rw [Nat.mul_add,Nat.mul_one,pow_add]
      have hS : V (k+1)=V k+Y^(2*k) := Finset.sum_range_succ (fun i => Y^(2*i)) k
      rw [hPow,hS,hk]
      ring
  let Ev := fun j : Fin N => if j.val%2=0 then a j else 0
  let Od := fun j : Fin N => if j.val%2=0 then 0 else a j
  let S := fun j : Fin N => C (a j)*Y^(j.val%2)*V (j.val/2)
  have hTerm (j : Fin N) : C (a j)*Y^j.val=C (Ev j)+Y*C (Od j)-(1-Y^2)*S j := by
    have hj : j.val=j.val%2+2*(j.val/2) := (Nat.mod_add_div j.val 2).symm
    have hP : Y^j.val=Y^(j.val%2)*(1+(Y^2-1)*V (j.val/2)) := by
      calc
        _ = Y^(j.val%2+2*(j.val/2)) := congrArg (fun k : ℕ => Y^k) hj
        _ = _ := by rw [pow_add,hG]
    rw [hP]
    by_cases h : j.val%2=0
    · simp only [Ev,Od,S,ite_eq_left h,map_zero,mul_zero,add_zero,h,pow_zero,mul_one]
      ring
    · have h' : j.val%2=1 := by
        have hL := Nat.mod_lt j.val (by decide : 0<2)
        omega
      simp only [Ev,Od,S,ite_eq_right h,map_zero,zero_add,h',pow_one]
      ring
  calc
    _ = ∑ j : Fin N, (C (Ev j)+Y*C (Od j)-(1-Y^2)*S j) :=
      Finset.sum_congr rfl (fun j _ => hTerm j)
    _ = C E+Y*C O+(1-Y^2)*Q := by
      simp only [E,O,Q,Ev,Od,S,V,Finset.sum_add_distrib,map_sum,
        Finset.mul_sum,mul_neg,sub_eq_add_neg,Finset.sum_neg_distrib]
      dsimp only [C]

end TuranConvex
