module
public import TuranConvex.FiniteRotationMonomialCasimirCoefficient
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- Ordered-pair rotation Casimir contraction on the unit sphere. The
diagonal monomial identity A_i x_i²=a_i(a_i−1)P is exactly what the
two-coordinate exponent shifts provide. All off-diagonal terms are
counted, with the exact factor two. -/
public theorem finite_rotation_casimir_sphere_contraction
    (d : ℕ) (a x A : Fin d→ℝ) (P : ℝ)
    (hUnit : (∑ i:Fin d,x i^2)=1)
    (hDiag : ∀ i:Fin d,A i*x i^2=a i*(a i-1)*P) :
    ((Finset.univ : Finset (Fin d)).sum (fun i : Fin d =>
      ((Finset.univ : Finset (Fin d)).erase i).sum (fun j : Fin d =>
        (A i * (x j)^2 + A j * (x i)^2 - (2 * a i * a j + a i + a j) * P)))) =
      2*((∑ i:Fin d,A i)-
        (∑ i:Fin d,a i)*((∑ i:Fin d,a i)+(d:ℝ)-2)*P) := by
  classical
  have hErase (f:Fin d→Fin d→ℝ) (i:Fin d) :
      (∑ j∈(Finset.univ : Finset (Fin d)).erase i,f i j)=
        ∑ j:Fin d,if i=j then 0 else f i j := by
    calc
      _ = ∑ j∈(Finset.univ : Finset (Fin d)).erase i,(if i=j then 0 else f i j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
      _ = _ := by
        have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
          (fun j=>if i=j then (0:ℝ) else f i j) (Finset.mem_univ i)
        rw [ite_eq_left rfl,add_zero] at hh
        exact hh
  have hSwap (f:Fin d→Fin d→ℝ) :
      (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,f j i)=
        ∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,f i j := by
    calc
      _ = ∑ i:Fin d,∑ j:Fin d,if i=j then 0 else f j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact hErase (fun i j=>f j i) i
      _ = ∑ i:Fin d,∑ j:Fin d,if i=j then 0 else f i j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij:i=j
        · simp [hij]
        · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij)]
      _ = _ := by
        symm
        apply Finset.sum_congr rfl
        intro i _
        exact hErase f i
  have hRow (i:Fin d) : (∑ j∈(Finset.univ : Finset (Fin d)).erase i,A i*x j^2)=
      A i-a i*(a i-1)*P := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin d)) (fun j=>x j^2)
      (Finset.mem_univ i)
    rw [hUnit] at hh
    have he : (∑ j∈(Finset.univ : Finset (Fin d)).erase i,x j^2)=1-x i^2 := eq_sub_of_add_eq hh
    rw [← Finset.mul_sum,he,mul_sub,mul_one,hDiag]
  have hFirst : (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,A i*x j^2)=
      (∑ i:Fin d,A i)-(∑ i:Fin d,a i*(a i-1))*P := by
    simp_rw [hRow,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hSecond : (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,A j*x i^2)=
      (∑ i:Fin d,A i)-(∑ i:Fin d,a i*(a i-1))*P :=
    (hSwap (fun i j=>A i*x j^2)).trans hFirst
  have hCoeff :
      (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,(2*a i*a j+a i + a j)*P)=
        2*(∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,a i*(a j+1))*P := by
    have hEq :
        (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,(2*a i*a j+a i + a j)*P)=
          ∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,(a i*(a j+1)+a j*(a i+1))*P := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq]
    simp_rw [add_mul,Finset.sum_add_distrib]
    have hFactor (f:Fin d→Fin d→ℝ) :
        (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,f i j*P)=
          (∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,f i j)*P := by
      simp_rw [Finset.sum_mul]
    rw [hFactor (fun i j=>a i*(a j+1)),hFactor (fun i j=>a j*(a i+1)),
      hSwap (fun i j=>a i*(a j+1))]
    ring
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hFirst,hSecond,hCoeff]
  have hTop := finite_rotation_monomial_casimir_coefficient d a
  calc
    _ = 2*((∑ i:Fin d,A i)-
        ((∑ i:Fin d,a i*(a i-1))+(∑ i:Fin d,∑ j∈(Finset.univ : Finset (Fin d)).erase i,a i*(a j+1)))*P) := by ring
    _ = _ := by rw [hTop]

end TuranConvex
