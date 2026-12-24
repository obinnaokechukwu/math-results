module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TuranConvex

/-- Literal sign reversal of a polynomial by its genuine finite
support. This is not a new degree assumption: every monomial
keeps its exponent array. -/
@[expose] public noncomputable def manuscriptTayAngularNegate
    {ι : Type*} (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ α ∈ P.support, MvPolynomial.monomial α
    ((-1:ℝ)^(α.sum (fun _ e => e))*P.coeff α)

public theorem manuscript_tay_angular_negate_degree
    {ι : Type*} (P : MvPolynomial ι ℝ) :
    (manuscriptTayAngularNegate P).totalDegree≤P.totalDegree := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro α hα
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hα)

public theorem manuscript_tay_angular_negate_eval
    {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (x : ι→ℝ) :
    MvPolynomial.eval x (manuscriptTayAngularNegate P) =
      MvPolynomial.eval (fun i => -x i) P := by
  classical
  have hProd (α : ι→₀ℕ) :
      (∏ i, (-x i)^α i)=(-1:ℝ)^(α.sum (fun _ e => e))*∏ i,x i^α i := by
    calc
      _=∏ i,(-1:ℝ)^α i*x i^α i := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← mul_pow,neg_one_mul]
      _=(∏ i,(-1:ℝ)^α i)*(∏ i,x i^α i) := Finset.prod_mul_distrib
      _=_ := by
        rw [Finset.prod_pow_eq_pow_sum,Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]
  rw [show manuscriptTayAngularNegate P=∑ α ∈ P.support,
    MvPolynomial.monomial α ((-1:ℝ)^(α.sum (fun _ e => e))*P.coeff α) from rfl,
    map_sum,MvPolynomial.eval_eq' (fun i => -x i) P]
  apply Finset.sum_congr rfl
  intro α _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),hProd]
  ring

/-- Project actual sphere parity to global polynomial parity
without changing the value on any sphere point where that
parity was already proved. Degree does not increase. -/
@[expose] public noncomputable def manuscriptTayAngularParity
    {ι : Type*} (ε : ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  MvPolynomial.C (1/2:ℝ)*(P+MvPolynomial.C ε*manuscriptTayAngularNegate P)

public theorem manuscript_tay_angular_parity_eval
    {ι : Type*} [Fintype ι] (ε : ℝ) (P : MvPolynomial ι ℝ) (x : ι→ℝ) :
    MvPolynomial.eval x (manuscriptTayAngularParity ε P)=
      (1/2:ℝ)*(MvPolynomial.eval x P+ε*MvPolynomial.eval (fun i => -x i) P) := by
  simp [manuscriptTayAngularParity,manuscript_tay_angular_negate_eval]

public theorem manuscript_tay_angular_parity_degree
    {ι : Type*} (ε : ℝ) (P : MvPolynomial ι ℝ) :
    (manuscriptTayAngularParity ε P).totalDegree≤P.totalDegree := by
  have hN := manuscript_tay_angular_negate_degree P
  have hC : (MvPolynomial.C ε*manuscriptTayAngularNegate P).totalDegree≤P.totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hN)
  have hS : (P+MvPolynomial.C ε*manuscriptTayAngularNegate P).totalDegree≤P.totalDegree :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le le_rfl hC)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hS)

public theorem manuscript_tay_angular_parity_exact
    {ι : Type*} [Fintype ι] (ε : ℝ) (hε : ε^2=1)
    (P : MvPolynomial ι ℝ) (x : ι→ℝ) :
    MvPolynomial.eval (fun i => -x i) (manuscriptTayAngularParity ε P)=
      ε*MvPolynomial.eval x (manuscriptTayAngularParity ε P) := by
  rw [manuscript_tay_angular_parity_eval,manuscript_tay_angular_parity_eval]
  simp only [neg_neg]
  calc
    _=(1/2:ℝ)*(MvPolynomial.eval (fun i => -x i) P+ε*MvPolynomial.eval x P) := rfl
    _=(1/2:ℝ)*(ε^2*MvPolynomial.eval (fun i => -x i) P+ε*MvPolynomial.eval x P) := by rw [hε,one_mul]
    _=_ := by ring

public theorem manuscript_tay_angular_parity_same
    {ι : Type*} [Fintype ι] (ε : ℝ) (hε : ε^2=1)
    (P : MvPolynomial ι ℝ) (x : ι→ℝ)
    (h : MvPolynomial.eval (fun i => -x i) P=ε*MvPolynomial.eval x P) :
    MvPolynomial.eval x (manuscriptTayAngularParity ε P)=MvPolynomial.eval x P := by
  rw [manuscript_tay_angular_parity_eval,h]
  calc
    _=(1/2:ℝ)*(MvPolynomial.eval x P+ε^2*MvPolynomial.eval x P) := by ring
    _=_ := by rw [hε]; ring

end TuranConvex
