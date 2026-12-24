module

public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Coefficientwise Bochner integration of a polynomial under real
specializations. The same measure and the same polynomial are used
for every real parameter. -/
public theorem manuscript_integral_joint_polynomial
    {X R : Type*} [MeasurableSpace X] [CommSemiring R] (μ : Measure X)
    (J : Polynomial R) (ρ : X → R →+* ℝ)
    (hI : ∀ k, Integrable (fun x => ρ x (J.coeff k)) μ) :
    ∃ W : Polynomial ℝ, ∀ s : ℝ,
      W.eval s = ∫ x, J.eval₂ (ρ x) s ∂μ := by
  let I := Finset.range (J.natDegree+1)
  let a := fun (k : ℕ) (x : X) => ρ x (J.coeff k)
  refine ⟨∑ k ∈ I, Polynomial.C (∫ x, a k x ∂μ)*Polynomial.X^k,fun s => ?_⟩
  have hS (x : X) : J.eval₂ (ρ x) s=∑ k ∈ I, a k x*s^k := by
    let ev : Polynomial R →+* ℝ := Polynomial.eval₂RingHom (ρ x) s
    have he := congrArg ev J.as_sum_range_C_mul_X_pow
    simpa only [I,a,map_sum,map_mul,map_pow,ev,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,Polynomial.eval₂_X] using he
  have hSum : (∫ x, (∑ k ∈ I, a k x*s^k) ∂μ)=
      ∑ k ∈ I, ∫ x, a k x*s^k ∂μ :=
    integral_finsetSum I (fun k _ => (hI k).mul_const (s^k))
  calc
    _ = ∑ k ∈ I, (∫ x, a k x ∂μ)*s^k := by
      change (Polynomial.evalRingHom s) (∑ k ∈ I,
        Polynomial.C (∫ x, a k x ∂μ)*Polynomial.X^k)=_
      simp only [map_sum,map_mul,map_pow,Polynomial.coe_evalRingHom,
        Polynomial.eval_C,Polynomial.eval_X]
    _ = ∑ k ∈ I, ∫ x, a k x*s^k ∂μ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const]
    _ = ∫ x, (∑ k ∈ I, a k x*s^k) ∂μ := hSum.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun x => (hS x).symm))

end TuranConvex
