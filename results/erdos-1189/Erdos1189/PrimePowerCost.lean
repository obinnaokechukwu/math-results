module
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Simpson's cost: one contribution `p-1` for every prime-power digit. -/
def primePowerCost (N : ℕ) : ℕ :=
  ∑ p ∈ N.factorization.support, N.factorization p * (p-1)

@[simp] theorem primePowerCost_zero : primePowerCost 0 = 0 := by
  simp [primePowerCost]

@[simp] theorem primePowerCost_one : primePowerCost 1 = 0 := by
  simp [primePowerCost]

theorem primePowerCost_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primePowerCost (a*b) = primePowerCost a + primePowerCost b := by
  change (a*b).factorization.sum (fun p j => j*(p-1)) =
    a.factorization.sum (fun p j => j*(p-1)) + b.factorization.sum (fun p j => j*(p-1))
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul ..)

theorem primePowerCost_prime {p : ℕ} (hp : p.Prime) : primePowerCost p = p-1 := by
  change p.factorization.sum (fun p j => j*(p-1)) = p-1
  rw [hp.factorization,Finsupp.sum_single_index]
  · simp
  · simp

theorem primePowerCost_pow {N : ℕ} (hN : N ≠ 0) (e : ℕ) :
    primePowerCost (N^e) = e * primePowerCost N := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,primePowerCost_mul (pow_ne_zero _ hN) hN,ih,Nat.succ_mul]

theorem primePowerCost_pow_two (e : ℕ) : primePowerCost (2^e) = e := by
  rw [primePowerCost_pow (by decide : (2:ℕ) ≠ 0),primePowerCost_prime Nat.prime_two]
  simp

theorem primePowerCost_mul_two_pow {N : ℕ} (hN : N ≠ 0) (e : ℕ) :
    primePowerCost (N*2^e) = primePowerCost N+e := by
  rw [primePowerCost_mul hN (pow_ne_zero _ (by decide)),primePowerCost_pow_two]

theorem primePowerCost_mono_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    primePowerCost a ≤ primePowerCost b := by
  obtain ⟨t,rfl⟩ := h
  rw [primePowerCost_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact Nat.le_add_right _ _

/-- Multiplying by the necessary number of twos attains any larger cost exactly. -/
theorem primePowerCost_fill {N k : ℕ} (hN : N ≠ 0) (h : primePowerCost N ≤ k) :
    ∃ M : ℕ, M ≠ 0 ∧ N ∣ M ∧ primePowerCost M = k := by
  refine ⟨N*2^(k-primePowerCost N),mul_ne_zero hN (pow_ne_zero _ (by decide)),dvd_mul_right _ _,?_⟩
  rw [primePowerCost_mul_two_pow hN]
  omega

/-- Every fixed-cost roster is finite: this is the literal bound used by the
paper's exact enumeration and relaxed divisor extremum. -/
theorem le_two_pow_primePowerCost (N : ℕ) : N ≤ 2^(primePowerCost N) := by
  refine induction_on_primes (motive:=fun N => N ≤ 2^(primePowerCost N)) ?_ ?_ ?_ N
  · simp
  · simp
  · intro p a hp ha
    by_cases hz : a = 0
    · simp [hz]
    · have hprime : p ≤ 2^(primePowerCost p) := by
        rw [primePowerCost_prime hp]
        have hlt := (p-1).lt_two_pow_self
        have hpos := hp.pos
        omega
      rw [primePowerCost_mul hp.ne_zero hz,pow_add]
      exact Nat.mul_le_mul hprime ha

end Erdos1189
