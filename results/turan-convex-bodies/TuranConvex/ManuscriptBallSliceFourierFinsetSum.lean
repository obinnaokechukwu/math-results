module
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

open Set MeasureTheory Polynomial
open scoped BigOperators
namespace TuranConvex

/-- A finite set of fixed-degree true ball-slice polynomials remains
one fixed-degree polynomial; the phase and the single physical
latitude integral are untouched. -/
public theorem manuscript_ball_slice_fourier_finset_sum
    {ι : Type*} (I : Finset ι) (P : ι → Polynomial ℝ) (N : ℕ)
    (hN : ∀ i∈I, (P i).natDegree≤N) (a : ℝ) (ha : 0≤a) :
    ∃ Q : Polynomial ℝ, Q.natDegree≤N ∧ ∀ z : ℂ,
      (∑ i ∈ I, ∫ y in (-1:ℝ)..1,
        Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^a*(P i).eval y)) =
      ∫ y in (-1:ℝ)..1, Complex.exp (z*(y:ℂ))*Complex.ofReal ((1-y^2)^a*Q.eval y) := by
  refine ⟨∑ i∈I,P i, Polynomial.natDegree_sum_le_of_forall_le _ _ hN,fun z => ?_⟩
  let w := fun y : ℝ => (1-y^2)^a
  let e := fun y : ℝ => Complex.exp (z*(y:ℂ))
  have hw : Continuous w :=
    (Real.continuous_rpow_const ha).comp (continuous_const.sub (continuous_id.pow 2))
  have he : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hI (i : ι) (_hi : i ∈ I) :
      IntervalIntegrable (fun y => e y*Complex.ofReal (w y*(P i).eval y)) volume (-1) 1 :=
    (he.mul (Complex.continuous_ofReal.comp (hw.mul (P i).continuous))).intervalIntegrable _ _
  change (∑ i ∈ I, ∫ y in (-1:ℝ)..1, e y*Complex.ofReal (w y*(P i).eval y)) =
    ∫ y in (-1:ℝ)..1, e y*Complex.ofReal (w y*(∑ i∈I,P i).eval y)
  rw [← intervalIntegral.integral_finsetSum hI]
  apply intervalIntegral.integral_congr
  intro y _
  simp only [Polynomial.eval_finsetSum,Finset.mul_sum,Complex.ofReal_sum]

end TuranConvex
