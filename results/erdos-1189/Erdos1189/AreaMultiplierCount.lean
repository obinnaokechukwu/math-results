module
public import Erdos1189.AreaOrderPoolGeometry
public import Erdos1189.AreaGreedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

def primeOrderPrimes {m:ℕ} (p:Fin m→ℕ) : Finset ℕ := univ.image p

theorem primeOrderCount_eq_zero_of_not_prime {m:ℕ} (p:Fin m→ℕ) (n a:ℕ)
    (ha:a∉primeOrderPrimes p) : primeOrderCount p n a=0 := by
  unfold primeOrderCount primeOrderPrefix
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact ha (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2.2⟩)

theorem area_log_divisors_of_roster (N:ℕ) (hN:N≠0) (P:Finset ℕ) (hP:N.primeFactors⊆P) :
    Real.log (N.divisors.card:ℝ)=∑ a∈P,Real.log ((N.factorization a:ℝ)+1) := by
  rw [Nat.card_divisors hN,Nat.cast_prod]
  have he : (∏ a∈N.primeFactors,((N.factorization a:ℝ)+1))=
      ∏ a∈P,((N.factorization a:ℝ)+1):=by
    apply prod_subset hP
    intro a ha hn
    have hz:N.factorization a=0:=by
      exact Finsupp.notMem_support_iff.mp hn
    simp [hz]
  simp_rw [Nat.cast_add,Nat.cast_one]
  rw [he]
  exact Real.log_prod (fun _ _=>by positivity)

theorem primeOrderProduct_log_card {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (n:ℕ) :
    Real.log ((primeOrderProduct p n).divisors.card:ℝ)=
      ∑ a∈primeOrderPrimes p,Real.log ((primeOrderCount p n a:ℝ)+1) := by
  have hsub:(primeOrderProduct p n).primeFactors⊆primeOrderPrimes p:=by
    intro a ha
    by_contra h
    have hz:=primeOrderCount_eq_zero_of_not_prime p n a h
    have hh: (primeOrderProduct p n).factorization a≠0 :=
      Finsupp.mem_support_iff.mp ha
    rw [primeOrderProduct_factorization p hp n a,hz] at hh
    exact hh rfl
  rw [area_log_divisors_of_roster _ (primeOrderProduct_pos p hp n).ne' _ hsub]
  simp_rw [primeOrderProduct_factorization p hp n]

theorem primeOrderMultiplier_log_card {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m) :
    Real.log ((primeOrderMultiplier p i).divisors.card:ℝ)=
      Real.log ((primeOrderProduct p i.val).divisors.card:ℝ)-
        Real.log ((primeOrderCount p i.val (p i):ℝ)+1) := by
  have hsub:(primeOrderMultiplier p i).primeFactors⊆primeOrderPrimes p:=by
    intro a ha
    by_contra h
    have hz:=primeOrderCount_eq_zero_of_not_prime p i.val a h
    have hh:(primeOrderMultiplier p i).factorization a≠0:=Finsupp.mem_support_iff.mp ha
    rw [primeOrderMultiplier_factorization p hp i a,hz] at hh
    split at hh <;> exact hh rfl
  rw [area_log_divisors_of_roster _ (primeOrderMultiplier_pos p hp i).ne' _ hsub,
    primeOrderProduct_log_card p hp i.val]
  simp_rw [primeOrderMultiplier_factorization p hp i]
  have hi:p i∈primeOrderPrimes p:=mem_image_of_mem p (mem_univ i)
  have hS : (∑ a∈primeOrderPrimes p,
        Real.log ((((if a=p i then 0 else primeOrderCount p i.val a):ℕ):ℝ)+1)) =
      ∑ a∈(primeOrderPrimes p).erase (p i),Real.log ((primeOrderCount p i.val a:ℝ)+1) := by
    rw [←sum_erase_add _ _ hi]
    simp only [ite_true,Nat.cast_zero,zero_add,Real.log_one,add_zero]
    apply sum_congr rfl
    intro a ha
    rw [ite_eq_right (mem_erase.mp ha).1]
  rw [hS,←sum_erase_add _ _ hi]
  ring

theorem primeOrderProduct_log_succ {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m) :
    Real.log ((primeOrderProduct p (i.val+1)).divisors.card:ℝ) =
      Real.log ((primeOrderProduct p i.val).divisors.card:ℝ) +
        segmentGain (primeOrderCount p i.val (p i)+1) := by
  rw [primeOrderProduct_log_card p hp,primeOrderProduct_log_card p hp]
  simp_rw [primeOrderCount_succ p i]
  have hi:p i∈primeOrderPrimes p:=mem_image_of_mem p (mem_univ i)
  rw [←sum_erase_add _ _ hi,←sum_erase_add _ _ hi]
  have he : (∑ a∈(primeOrderPrimes p).erase (p i),
      Real.log (((primeOrderCount p i.val a+(if p i=a then 1 else 0):ℕ):ℝ)+1)) =
        ∑ a∈(primeOrderPrimes p).erase (p i),Real.log ((primeOrderCount p i.val a:ℝ)+1) := by
    apply sum_congr rfl
    intro a ha
    rw [ite_eq_right (mem_erase.mp ha).1.symm,add_zero]
  rw [he,ite_eq_left rfl]
  simp only [Nat.cast_add,Nat.cast_one]
  unfold segmentGain
  have hLog : Real.log ((primeOrderCount p i.val (p i):ℝ)+1+1)=
      Real.log ((primeOrderCount p i.val (p i):ℝ)+1)+
        Real.log (1+1/((primeOrderCount p i.val (p i)+1:ℕ):ℝ)) := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [hLog]
  ring

end Erdos1189
