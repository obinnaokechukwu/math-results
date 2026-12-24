module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators
namespace TuranConvex

/-- Exact squared integral norm of a finite orthogonal family. Every
cross term vanishes, with no appeal to a Hilbert-space instance. -/
public theorem finite_orthogonal_integral_square
    {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (μ : Measure X) (f : I→X→ℝ) (a n : I→ℝ)
    (hInt : ∀ i j, Integrable (fun x => f i x*f j x) μ)
    (hDiag : ∀ i, (∫ x,f i x*f i x ∂μ)=n i)
    (hOrth : ∀ i j,i≠j → (∫ x,f i x*f j x ∂μ)=0) :
    (∫ x, (∑ i,a i*f i x)^2 ∂μ)=∑ i,(a i)^2*n i := by
  have hTermInt (i j:I) : Integrable (fun x => (a i*a j)*(f i x*f j x)) μ :=
    (hInt i j).const_mul _
  have hInner (i:I) : Integrable (fun x => ∑ j,(a i*a j)*(f i x*f j x)) μ :=
    integrable_finsetSum _ (fun j _ => hTermInt i j)
  have hExpand (x:X) : (∑ i,a i*f i x)^2 =
      ∑ i:I,∑ j:I,(a i*a j)*(f i x*f j x) := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∫ x, (∑ i:I,∑ j:I,(a i*a j)*(f i x*f j x)) ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall hExpand)
    _ = ∑ i:I, (∫ x,∑ j:I,(a i*a j)*(f i x*f j x) ∂μ) := by
      exact integral_finsetSum _ (fun i _ => hInner i)
    _ = ∑ i:I, ∑ j:I,(a i*a j)*(∫ x,f i x*f j x ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _=>hTermInt i j)]
      simp only [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hDiag,pow_two]
      · intro j _ hj
        rw [hOrth i j hj.symm,mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))

end TuranConvex
