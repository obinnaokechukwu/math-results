module
public import Erdos1189.PhysicalMultiplierChoice
public import Erdos1189.OrderedAuxDigits
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Explicit ambient product of all prime powers used by the
construction; no lcm existence assumption is made. -/
def physicalPrimePeriod (P:Finset ℕ) (E:ℕ→ℕ) : ℕ :=
  ∏ p∈P,p^E p

theorem physicalPrimePeriod_pos (P:Finset ℕ) (E:ℕ→ℕ)
    (hP:∀ p∈P,p.Prime) : 0<physicalPrimePeriod P E :=
  Finset.prod_pos (fun p hp=>pow_pos (hP p hp).pos _)

theorem physicalPrimePeriod_factorization (P:Finset ℕ) (E:ℕ→ℕ)
    (hP:∀ p∈P,p.Prime) (q:ℕ) :
    (physicalPrimePeriod P E).factorization q=if q∈P then E q else 0 := by
  classical
  unfold physicalPrimePeriod
  rw [Nat.factorization_prod_apply (fun p hp=>pow_ne_zero _ (hP p hp).ne_zero)]
  calc
    _ = ∑ p∈P,if q=p then E p else 0:=by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hP p hp).factorization_pow,Finsupp.single_apply]
    _ = _ := by simp

theorem physicalPrimePeriod_primeFactors (P:Finset ℕ) (E:ℕ→ℕ)
    (hP:∀ p∈P,p.Prime) (hE:∀ p∈P,0<E p) :
    (physicalPrimePeriod P E).primeFactors=P := by
  ext q
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,physicalPrimePeriod_factorization P E hP]
  by_cases h:q∈P
  · simp [h,(hE q h).ne']
  · simp [h]

/-- A positive integer divides the actual ambient period precisely
when its prime factors and their full levels fit its chosen roster. -/
theorem dvd_physicalPrimePeriod (P:Finset ℕ) (E:ℕ→ℕ)
    (hP:∀ p∈P,p.Prime) {n:ℕ} (hn:0<n)
    (h:∀ q∈n.primeFactors,q∈P ∧ n.factorization q≤E q) :
    n∣physicalPrimePeriod P E := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (physicalPrimePeriod_pos P E hP).ne').mp
  intro q
  rw [physicalPrimePeriod_factorization P E hP]
  by_cases hq:q∈n.primeFactors
  · rw [ite_eq_left (h q hq).1]
    exact (h q hq).2
  · have hz:n.factorization q=0:=Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    rw [hz]
    exact Nat.zero_le _

theorem basePeriod_primeFactor_iff (Y p:ℕ) :
    p∈(basePeriod Y).primeFactors↔p.Prime ∧ p≤Y := by
  constructor
  · intro hp
    exact ⟨Nat.prime_of_mem_primeFactors hp,base_divisor_prime_le (dvd_refl _) hp⟩
  · rintro ⟨hp,hY⟩
    exact hp.mem_primeFactors (dvd_basePeriod hp.pos hY) (basePeriod_pos Y).ne'

theorem basePeriod_max_power_le {Y p:ℕ} (hp:p.Prime) (hY:p≤Y) :
    p^(basePeriod Y).factorization p≤Y := by
  have hm:p∈(basePeriod Y).primeFactors:=(basePeriod_primeFactor_iff Y p).mpr ⟨hp,hY⟩
  have he:0<(basePeriod Y).factorization p:=Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hd:p^(basePeriod Y).factorization p∣basePeriod Y:=Nat.ordProj_dvd _ _
  have hv:ValidModuli (Finset.Icc 2 Y):=fun n hn=>(Finset.mem_Icc.mp hn).1
  have hd':p^(basePeriod Y).factorization p∣commonPeriod (Finset.Icc 2 Y):=
    hd.trans (dvd_of_eq (basePeriod_eq_valid Y))
  obtain ⟨n,hn,hnd⟩:=primePow_dvd_period_find _ hv hp he hd'
  exact (Nat.le_of_dvd (by have h:=hv n hn;omega) hnd).trans (Finset.mem_Icc.mp hn).2

/-- Base digit ending multipliers (the exact integers 1,…,p−1),
all distinct and already available in the base period. -/
def baseEndingMultipliers (p:ℕ) : Finset ℕ:=Finset.Icc 1 (p-1)

theorem baseEndingMultipliers_card (p:ℕ) :
    (baseEndingMultipliers p).card=p-1 := by simp [baseEndingMultipliers]

theorem baseEndingMultipliers_actual {Y p:ℕ} (hY:p≤Y) {d:ℕ}
    (hd:d∈baseEndingMultipliers p) :
    0<d ∧ d∣basePeriod Y ∧
      ∀ q∈d.primeFactors,q<p ∧ q≤Y := by
  have h:=Finset.mem_Icc.mp hd
  have hd0:0<d:=h.1
  have hdlt:d<p:=by omega
  exact ⟨hd0,dvd_basePeriod hd0 (hdlt.le.trans hY),
    fun q hq=>⟨earlier_primes_of_small_multiplier hd0 hdlt q hq,
      (earlier_primes_of_small_multiplier hd0 hdlt q hq).le.trans hY⟩⟩

/-- The full power of every old prime stays small even after one
additional odd digit or a fixed number of binary extras. -/
theorem extra_maximal_power_bound {Y p:ℕ} (hp:p.Prime) (hY:p≤Y) (J:ℕ)
    (k:ℕ) (hk:k≤if p=2 then J else 1) :
    p^((basePeriod Y).factorization p+k)≤max (2^J*Y) (Y*Y) := by
  rw [pow_add]
  have hb:=basePeriod_max_power_le hp hY
  by_cases he:p=2
  · subst p
    have hk':k≤J:=by simpa using hk
    exact (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hk')).trans
      (by rw [Nat.mul_comm Y];exact le_max_left _ _)
  · have hk':k≤1:=by simpa [he] using hk
    have hkpow:p^k≤Y:=(Nat.pow_le_pow_right hp.pos hk').trans (by simpa using hY)
    exact (Nat.mul_le_mul hb hkpow).trans (le_max_right _ _)

end Erdos1189
