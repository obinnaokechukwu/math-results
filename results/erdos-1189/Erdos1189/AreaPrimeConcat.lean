module
public import Erdos1189.AreaPrimeOrder
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Literal concatenation of finite prime sequences, retaining the
actual position of every previous prime. -/
def primeConcat {m n:ℕ} (p:Fin m→ℕ) (q:Fin n→ℕ) : Fin (m+n)→ℕ :=
  Fin.addCases p q

theorem primeConcat_prime {m n:ℕ} (p:Fin m→ℕ) (q:Fin n→ℕ)
    (hp:∀ i,(p i).Prime) (hq:∀ i,(q i).Prime) :
    ∀ i,(primeConcat p q i).Prime := by
  intro i
  refine Fin.addCases (fun j=>?_ ) (fun j=>?_ ) i
  · simpa [primeConcat] using hp j
  · simpa [primeConcat] using hq j

theorem primeOrderCount_indicator {m:ℕ} (p:Fin m→ℕ) (n a:ℕ) :
    primeOrderCount p n a=∑ i:Fin m,if i.val<n∧p i=a then 1 else 0 := by
  classical
  unfold primeOrderCount primeOrderPrefix
  rw [←sum_filter]
  simp

theorem primeOrderCount_concat {m n:ℕ} (p:Fin m→ℕ) (q:Fin n→ℕ) (k a:ℕ) :
    primeOrderCount (primeConcat p q) k a=
      primeOrderCount p k a+primeOrderCount q (k-m) a := by
  classical
  simp_rw [primeOrderCount_indicator]
  rw [Fin.sum_univ_add]
  simp only [primeConcat,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  apply sum_congr rfl
  intro i _
  have he:(m+i.val<k)↔i.val<k-m:=by omega
  simp only [he]

theorem primeOrderCount_full_const (m n a p:ℕ) (hn:m≤n) :
    primeOrderCount (fun _:Fin m=>p) n a=if p=a then m else 0 := by
  classical
  unfold primeOrderCount primeOrderPrefix
  by_cases h:p=a
  · rw [ite_eq_left h]
    have he:(univ:Finset (Fin m)).filter (fun i=>i.val<n∧p=a)=univ:=by
      ext i
      simp [h,i.isLt.trans_le hn]
    simp [he]
  · rw [ite_eq_right h]
    simp [h]

theorem primeOrderCount_eq_zero_prefix {m:ℕ} (p:Fin m→ℕ) (a:ℕ) :
    primeOrderCount p 0 a=0 := by simp [primeOrderCount,primeOrderPrefix]

theorem primeConcat_cost {m n:ℕ} (p:Fin m→ℕ) (q:Fin n→ℕ) :
    (∑ i:Fin (m+n),(primeConcat p q i-1))=
      (∑ i:Fin m,(p i-1))+(∑ i:Fin n,(q i-1)) := by
  rw [Fin.sum_univ_add]
  simp only [primeConcat,Fin.addCases_left,Fin.addCases_right]

end Erdos1189
