module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial

namespace TuranConvex

/-- Odd latitude reduction from the even product y*A.
The actual even-coordinate averaging theorem may be applied
to the product of an odd amplitude with the axial linear
polynomial. Its resulting polynomial vanishes at zero and
can be divided by X. Coefficient continuity is preserved by
the exact shift of coefficients, not by continuity of choice. -/
public theorem manuscript_tay_odd_latitude_from_even_product
    {Θ : Type*} [TopologicalSpace Θ]
    (A : Θ → ℝ → ℝ) (Q : Θ → Polynomial ℝ) (r : ℕ)
    (hQ : ∀ θ, (Q θ).natDegree≤r)
    (hC : ∀ j, Continuous (fun θ => (Q θ).coeff j))
    (hA0 : ∀ θ, A θ 0=0)
    (hEq : ∀ θ (y : ℝ), 0≤1-y^2 → (Q θ).eval (y^2)=y*A θ y) :
    ∃ R : Θ → Polynomial ℝ,
      (∀ θ, (R θ).natDegree≤r) ∧
      (∀ j, Continuous (fun θ => (R θ).coeff j)) ∧
      ∀ θ (y : ℝ), 0≤1-y^2 → A θ y=y*(R θ).eval (y^2) := by
  classical
  have hDiv (θ : Θ) : (Polynomial.X : Polynomial ℝ)∣Q θ := by
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa using hEq θ 0 (by norm_num)
  let R : Θ → Polynomial ℝ := fun θ => (hDiv θ).choose
  have hR (θ : Θ) : Q θ=Polynomial.X*R θ := (hDiv θ).choose_spec
  refine ⟨R,?_,?_,?_⟩
  · intro θ
    by_cases hz : R θ=0
    · rw [hz,Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have he := Polynomial.natDegree_mul Polynomial.X_ne_zero hz
      rw [Polynomial.natDegree_X] at he
      have hh := hQ θ
      rw [hR θ,he] at hh
      exact (Nat.le_add_left _ _).trans hh
  · intro j
    have hshift (θ : Θ) : (R θ).coeff j=(Q θ).coeff (j+1) := by
      rw [hR θ,Polynomial.coeff_X_mul]
    exact (hC (j+1)).congr (fun θ => (hshift θ).symm)
  · intro θ y hy
    by_cases hz : y=0
    · subst y
      simp [hA0 θ]
    · have he := hEq θ y hy
      rw [hR θ,Polynomial.eval_mul,Polynomial.eval_X] at he
      apply mul_left_cancel₀ hz
      calc
        y*A θ y = y^2*(R θ).eval (y^2) := he.symm
        _ = y*(y*(R θ).eval (y^2)) := by ring

end TuranConvex
