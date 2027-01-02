module
public import Erdos1189.AreaPrimeOrder
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Actual allowed multiplier product from strictly earlier primes
different from the current prime. -/
def primeOrderMultiplier {m:ℕ} (p:Fin m→ℕ) (i:Fin m) : ℕ :=
  ∏ j∈univ.filter (fun j:Fin m=>j.val<i.val∧p j≠p i),p j

def primeOrderPool {m:ℕ} (p:Fin m→ℕ) (i:Fin m) : Finset ℕ :=
  (primeOrderMultiplier p i).divisors.image
    (fun d=>p i^(primeOrderCount p i.val (p i)+1)*d)

def primeOrderPeriod {m:ℕ} (p:Fin m→ℕ) : ℕ := 2*primeOrderProduct p m

theorem primeOrderMultiplier_pos {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m) :
    0<primeOrderMultiplier p i := prod_pos (fun j _=>(hp j).pos)

theorem primeOrderMultiplier_factorization {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) (a:ℕ) :
    (primeOrderMultiplier p i).factorization a=
      if a=p i then 0 else primeOrderCount p i.val a := by
  classical
  unfold primeOrderMultiplier primeOrderCount primeOrderPrefix
  rw [Nat.factorization_prod_apply (fun j _=>(hp j).ne_zero)]
  simp_rw [Nat.Prime.factorization (hp _),Finsupp.single_apply]
  by_cases h:a=p i
  · rw [ite_eq_left h]
    apply sum_eq_zero
    intro j hj
    have hh: p j≠p i:=(mem_filter.mp hj).2.2
    simp [h,hh.symm]
  · rw [ite_eq_right h]
    have he:(univ.filter (fun j:Fin m=>j.val<i.val∧p j≠p i)).filter
        (fun j=>p j=a)=univ.filter (fun j=>j.val<i.val∧p j=a):=by
      ext j
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · exact fun hh=>⟨hh.1.1,hh.2⟩
      · exact fun hh=>⟨⟨hh.1,hh.2.trans_ne h⟩,hh.2⟩
    simp_rw [eq_comm (a:=a)]
    rw [←sum_filter,he]
    simp

theorem primeOrderPeriod_pos {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) :
    0<primeOrderPeriod p:=Nat.mul_pos (by decide) (primeOrderProduct_pos p hp m)

theorem primeOrderPeriod_factorization {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (a:ℕ) :
    (primeOrderPeriod p).factorization a=primeOrderCount p m a+(if a=2 then 1 else 0) := by
  unfold primeOrderPeriod
  rw [Nat.factorization_mul (by decide) (primeOrderProduct_pos p hp m).ne',
      add_apply,primeOrderProduct_factorization p hp m a,
      Nat.Prime.factorization Nat.prime_two,Finsupp.single_apply]
  by_cases h:a=2 <;> simp [h,add_comm]

theorem primeOrderPool_card {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (i:Fin m) :
    (primeOrderPool p i).card=(primeOrderMultiplier p i).divisors.card := by
  unfold primeOrderPool
  apply card_image_of_injective
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (hp i).pos) h

/-- Every literal row in a pool has the current prime at its exact
new level, and no coordinate outside the actual current prefix. -/
theorem primeOrderPool_factorization {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) {r:ℕ} (hr:r∈primeOrderPool p i) :
    2≤r ∧ r.factorization (p i)=primeOrderCount p i.val (p i)+1 ∧
      ∀ a,r.factorization a≤primeOrderCount p (i.val+1) a := by
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hr
  have hd0:0<d:=Nat.pos_of_mem_divisors hd
  have hM:=primeOrderMultiplier_pos p hp i
  have hfac := (Nat.factorization_le_iff_dvd hd0.ne' hM.ne').mpr (Nat.dvd_of_mem_divisors hd)
  let l:=primeOrderCount p i.val (p i)+1
  have hl:0<l:=by unfold l;omega
  have hpow:0<p i^l:=Nat.pow_pos (hp i).pos
  have h2:2≤p i^l:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [hk,pow_succ]
    have hh:=Nat.mul_le_mul_right (p i) (show 1≤p i^k from Nat.pow_pos (hp i).pos)
    exact (hp i).two_le.trans (by simpa using hh)
  have hr2:2≤p i^l*d:= h2.trans (by simpa using Nat.mul_le_mul_left (p i^l) hd0)
  have hF (a:ℕ) : (p i^l*d).factorization a=
      (if a=p i then l else 0)+d.factorization a := by
    rw [Nat.factorization_mul hpow.ne' hd0.ne',add_apply,
        Nat.Prime.factorization_pow (hp i),Finsupp.single_apply]
  have hD (a:ℕ):d.factorization a≤if a=p i then 0 else primeOrderCount p i.val a:=by
    rw [←primeOrderMultiplier_factorization p hp i a]
    exact hfac a
  refine ⟨hr2,?_,?_⟩
  · have hz:d.factorization (p i)=0:=by have hh:=hD (p i);simp at hh;exact hh
    rw [hF,ite_eq_left rfl,hz,add_zero]
  · intro a
    rw [hF,primeOrderCount_succ]
    by_cases ha:a=p i
    · have hh:=hD a
      simp [ha] at hh
      simp [ha,l,hh]
    · have hh:=hD a
      simp only [ite_eq_right ha] at hh
      simpa [ha,Ne.symm ha] using hh

theorem primeOrderPool_valid {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (i:Fin m) {r:ℕ} (hr:r∈primeOrderPool p i) :
    2≤r∧r∣primeOrderPeriod p := by
  obtain ⟨hr2,_,hfac⟩:=primeOrderPool_factorization p hp i hr
  refine ⟨hr2,?_⟩
  apply (Nat.factorization_le_iff_dvd (by omega) (primeOrderPeriod_pos p hp).ne').mp
  intro a
  rw [primeOrderPeriod_factorization p hp a]
  exact (hfac a).trans ((primeOrderCount_mono p (show i.val+1≤m by omega) a).trans (Nat.le_add_right _ _))

end Erdos1189
