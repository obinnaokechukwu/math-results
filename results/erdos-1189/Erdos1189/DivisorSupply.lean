module
public import Erdos1189.PrimeDigitCost
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- The actual lcm of all positive integers through the bound Y. -/
def basePeriod (Y : ℕ) : ℕ := commonPeriod (Finset.Icc 1 Y)

theorem basePeriod_pos (Y : ℕ) : 0 < basePeriod Y := by
  apply Nat.pos_of_ne_zero
  unfold basePeriod commonPeriod
  exact Finset.lcm_ne_zero_iff.mpr (fun n hn => by
    change n ≠ 0
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)

theorem dvd_basePeriod {Y d : ℕ} (hd : 0 < d) (hY : d ≤ Y) :
    d ∣ basePeriod Y :=
  modulus_dvd_period (Finset.mem_Icc.mpr ⟨hd,hY⟩)

theorem dvd_basePeriod_of_prime_powers {Y n : ℕ} (hn:0<n)
    (h:∀ p∈n.primeFactors,p^n.factorization p≤Y) : n∣basePeriod Y := by
  apply (Nat.factorization_le_iff_dvd hn.ne' (basePeriod_pos Y).ne').mp
  intro p
  by_cases hp:p∈n.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (basePeriod_pos Y).ne').mp
      (dvd_basePeriod (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (h p hp))
  · have hz : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      rwa [Nat.support_factorization]
    rw [hz]
    exact Nat.zero_le _

/-- In a product of distinct primes each prime contributes at most
its own first power. -/
theorem distinct_prime_product_factorization (P : Finset ℕ)
    (hP:∀ p∈P,p.Prime) (q:ℕ) :
    (∏ p∈P,p).factorization q = if q∈P then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp=>(hP p hp).ne_zero)]
  calc
    _ = ∑ p∈P, if q=p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hP p hp).factorization,Finsupp.single_apply]
    _ = _ := by simp

/-- The products Pv used in the manuscript are genuine divisors even
when v shares a prime with P. All full prime powers are at most B*V. -/
theorem prime_product_mul_dvd_basePeriod
    (P : Finset ℕ) (v B V Y : ℕ) (hv:0<v) (hvV:v≤V)
    (hB:1≤B) (hP:∀ p∈P,p.Prime ∧ p≤B) (hY:B*V≤Y) :
    (∏ p∈P,p)*v ∣ basePeriod Y := by
  let m:=∏ p∈P,p
  have hm:0<m:=Finset.prod_pos (fun p hp=>(hP p hp).1.pos)
  apply dvd_basePeriod_of_prime_powers (Nat.mul_pos hm hv)
  intro q hq
  have hqp:0<q:=(Nat.prime_of_mem_primeFactors hq).pos
  rw [Nat.factorization_mul hm.ne' hv.ne',add_apply,pow_add]
  have hvd:q^v.factorization q∣v:=Nat.ordProj_dvd _ _
  have hvle:q^v.factorization q≤V:=(Nat.le_of_dvd hv hvd).trans hvV
  have hmle:q^m.factorization q≤B:=by
    change q^(∏ p∈P,p).factorization q≤B
    rw [distinct_prime_product_factorization P (fun p hp=>(hP p hp).1) q]
    split
    · simpa using (hP q ‹q∈P›).2
    · simpa using hB
  exact (Nat.mul_le_mul hmle hvle).trans hY

/-- Exact surviving divisor roster and the pair roster used to count
it. The multiplier starts at 1 and ends at floor(X/P). -/
def boundedBaseDivisors (Y X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>n∣basePeriod Y)

def divisorPairs (F : Finset (Finset ℕ)) (X : ℕ) :
    Finset (Finset ℕ × ℕ) :=
  (F.product (Finset.Icc 1 X)).filter
    (fun z=>z.2≤X/(∏ p∈z.1,p))

def pairProduct (z : Finset ℕ × ℕ) : ℕ := (∏ p∈z.1,p)*z.2

theorem mem_divisorPairs {F : Finset (Finset ℕ)} {X : ℕ}
    {z : Finset ℕ × ℕ} :
    z∈divisorPairs F X ↔ z.1∈F ∧ 1≤z.2 ∧ z.2≤X ∧
      z.2≤X/(∏ p∈z.1,p) := by
  simp [divisorPairs,and_assoc]

/-- The number of distinct large prime factors of a positive integer n
bounded by X is at most K if A^(K+1)>X. -/
theorem large_factor_card (A X K n : ℕ) (hA:2≤A) (hn:0<n)
    (hnX:n≤X) (hK:X<A^(K+1)) :
    ((n.primeFactors).filter (fun p=>A≤p)).card≤K := by
  let L:=(n.primeFactors).filter (fun p=>A≤p)
  have hdiv : (∏ p∈L,p)∣n := by
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hlower : A^L.card≤∏ p∈L,p:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp=>(Finset.mem_filter.mp hp).2)
  by_contra he
  change ¬ L.card≤K at he
  have hcard:K+1≤L.card:=by omega
  have hpow:=Nat.pow_le_pow_right (by omega:0<A) hcard
  exact (not_le_of_gt hK)
    (hpow.trans (hlower.trans ((Nat.le_of_dvd hn hdiv).trans hnX)))

/-- Finite, exact many-to-one count, with the constant 2^K obtained
from all possible subsets of the large prime factors of the result.
No arbitrary multiplier or injectivity assumption is needed. -/
theorem divisor_pairs_bounded (F : Finset (Finset ℕ)) (A B V X Y K : ℕ)
    (hA:2≤A) (hB:1≤B) (hK:X<A^(K+1)) (hY:B*V≤Y)
    (hF:∀ P∈F,∀ p∈P,p.Prime ∧ A≤p ∧ p≤B)
    (hV:∀ P∈F,X/(∏ p∈P,p)≤V) :
    (divisorPairs F X).card ≤ 2^K*(boundedBaseDivisors Y X).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (s:=divisorPairs F X)
    (t:=boundedBaseDivisors Y X) (f:=pairProduct) ?_ (2^K) ?_
  · intro z hz
    have h:=mem_divisorPairs.mp hz
    have hm : 0 < ∏ p∈z.1,p:=Finset.prod_pos (fun p hp=>(hF z.1 h.1 p hp).1.pos)
    have hzpos : 0<pairProduct z:=Nat.mul_pos hm h.2.1
    have hzX : pairProduct z≤X:=by
      unfold pairProduct
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp h.2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzpos,hzX⟩,
      prime_product_mul_dvd_basePeriod z.1 z.2 B V Y h.2.1
        (h.2.2.2.trans (hV z.1 h.1)) hB
        (fun p hp=>⟨(hF z.1 h.1 p hp).1,(hF z.1 h.1 p hp).2.2⟩) hY⟩
  · intro n hn
    have hnx:=Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    let L:=(n.primeFactors).filter (fun p=>A≤p)
    have hcard : L.card≤K:=large_factor_card A X K n hA hnx.1 hnx.2 hK
    calc
      _ ≤ L.powerset.card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro z hz
          have hf:=Finset.mem_filter.mp hz
          have h:=mem_divisorPairs.mp hf.1
          apply Finset.mem_powerset.mpr
          intro p hp
          have hd:p∣pairProduct z:=
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) _
          rw [hf.2] at hd
          exact Finset.mem_filter.mpr ⟨(hF z.1 h.1 p hp).1.mem_primeFactors hd
            (Nat.ne_of_gt hnx.1),(hF z.1 h.1 p hp).2.1⟩
        · intro a ha b hb he
          have hfa:=Finset.mem_filter.mp ha
          have hfb:=Finset.mem_filter.mp hb
          have hm:0<∏ p∈a.1,p:=Finset.prod_pos
            (fun p hp=>(hF a.1 (mem_divisorPairs.mp hfa.1).1 p hp).1.pos)
          have heq:=hfa.2.trans hfb.2.symm
          unfold pairProduct at heq
          rw [←he] at heq
          exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hm heq)
      _ = 2^L.card := Finset.card_powerset _
      _ ≤ 2^K := Nat.pow_le_pow_right (by decide) hcard

end Erdos1189
