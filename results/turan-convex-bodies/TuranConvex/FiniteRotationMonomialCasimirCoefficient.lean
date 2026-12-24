module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace TuranConvex

/-- Exact coefficient of the top-degree monomial in the sphere rotation
Casimir. Its positive lower-degree terms are handled by the actual
monomial shift identity. The scalar top-degree eigenvalue is
l(l+d−2), with l the total exponent. -/
public theorem finite_rotation_monomial_casimir_coefficient
    (d : ℕ) (a : Fin d→ℝ) :
    (∑ i:Fin d,a i*(a i-1))+
      (∑ i:Fin d,∑ j∈Finset.univ.erase i,a i*(a j+1)) =
      (∑ i:Fin d,a i)*((∑ i:Fin d,a i)+(d:ℝ)-2) := by
  classical
  have hRow (i:Fin d) :
      a i*(a i-1)+(∑ j∈Finset.univ.erase i,a i*(a j+1)) =
        a i*((∑ j:Fin d,a j)+(d:ℝ)-2) := by
    have hErase := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
      (fun j=>a i*(a j+1)) (Finset.mem_univ i)
    have hBig : (∑ j:Fin d,a i*(a j+1)) =
        a i*((∑ j:Fin d,a j)+(d:ℝ)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp
    rw [hBig] at hErase
    calc
      _ = ((∑ j∈Finset.univ.erase i,a i*(a j+1))+a i*(a i+1))-2*a i := by ring
      _ = _ := by rw [hErase]; ring
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i:Fin d,a i*((∑ j:Fin d,a j)+(d:ℝ)-2) :=
      Finset.sum_congr rfl (fun i _=>hRow i)
    _ = _ := by rw [Finset.sum_mul]

end TuranConvex
