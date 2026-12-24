module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- Finite wedge pairing for actual coordinate rotations. On the unit
sphere and for tangent fields this is exactly twice their Euclidean pairing
when all ordered pairs are included. -/
public theorem finite_rotation_wedge_pairing
    {ι : Type*} [Fintype ι] (x g h : ι → ℝ) :
    (∑ i, ∑ j, (x i*g j-x j*g i)*(x i*h j-x j*h i)) =
      2*((∑ i,x i^2)*(∑ j,g j*h j)-(∑ i,x i*g i)*(∑ j,x j*h j)) := by
  calc
    _ = ∑ i,∑ j,(x i^2*(g j*h j)+(g i*h i)*x j^2-
        (x i*h i)*(x j*g j)-(x i*g i)*(x j*h j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
      ring

/-- Contraction of the second derivative tensor against every coordinate
rotation velocity. No spherical harmonic or manifold theorem is used. -/
public theorem finite_rotation_second_tensor_contraction
    {ι : Type*} [Fintype ι] (x : ι→ℝ) (H : ι→ι→ℝ) :
    (∑ i,∑ j,(x i^2*H j j+x j^2*H i i-2*x i*x j*H i j)) =
      2*((∑ i,x i^2)*(∑ i,H i i)-(∑ i,∑ j,x i*x j*H i j)) := by
  calc
    _ = ∑ i,∑ j,(x i^2*H j j+H i i*x j^2-2*(x i*x j*H i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
      ring

/-- The required acceleration term of the actual rotations, summed over
all ordered off-diagonal coordinate pairs. -/
public theorem finite_rotation_acceleration_contraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x g : ι→ℝ) :
    (∑ i,∑ j,if i=j then 0 else -(x i*g i+x j*g j)) =
      -2*((Fintype.card ι:ℝ)-1)*(∑ i,x i*g i) := by
  have hDiag (i:ι) : (∑ j:ι,if i=j then 2*x i*g i else 0) = 2*x i*g i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (Ne.symm hj)
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  calc
    _ = ∑ i,∑ j, (-(x i*g i+x j*g j)+(if i=j then 2*x i*g i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i=j
      · subst j
        simp
        ring
      · simp only [ite_eq_right h,add_zero]
    _ = _ := by
      let M := ∑ i:ι,x i*g i
      let N : ℝ := Fintype.card ι
      have hRow (i:ι) :
          (∑ j:ι, (-(x i*g i+x j*g j)+(if i=j then 2*x i*g i else 0))) =
            -(N*(x i*g i)+M)+2*x i*g i := by
        rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hDiag,Finset.sum_add_distrib,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp_rw [hRow]
      have hFirst : (∑ i:ι,(N*(x i*g i)+M))=N*M+N*M := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hSecond : (∑ i:ι,2*x i*g i)=2*M := by
        simp_rw [mul_assoc]
        rw [←Finset.mul_sum]
      rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,hFirst,hSecond]
      change -(N*M+N*M)+2*M= -2*(N-1)*M
      ring

end TuranConvex
