module
public import Erdos1189.PrimePowerCost
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

private theorem primeFactor_strict (n : ℕ) (hn : 3 ≤ n) :
    n < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = (n-1)+1 by omega, pow_succ]
    omega

private theorem largeFactor_strict (n : ℕ) (hn : 4 ≤ n) :
    4*n < 3*2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-1 = (n-1)+1 by omega, pow_succ]
    omega

/-- The exact equality alternatives behind (prod), proved by multiplication
    of prime factors. The power of two and the single factor three are the
    only two alternatives to a strict deficit. -/
theorem primePowerCost_shape (N : ℕ) (hN : N ≠ 0) :
    N = 2^(primePowerCost N) ∨
      (∃ e : ℕ, N = 3*2^e ∧ primePowerCost N = e+2) ∨
      4*N < 3*2^(primePowerCost N) := by
  revert hN
  refine induction_on_primes (motive := fun N => N ≠ 0 →
    N = 2^(primePowerCost N) ∨
      (∃ e : ℕ,N = 3*2^e ∧ primePowerCost N = e+2) ∨
      4*N < 3*2^(primePowerCost N)) ?_ ?_ ?_ N
  · intro h
    exact False.elim (h rfl)
  · intro _
    left
    simp
  · intro p a hp ih hpa
    have ha0 := right_ne_zero_of_mul hpa
    have hc : primePowerCost (p*a) = p-1 + primePowerCost a := by
      rw [primePowerCost_mul hp.ne_zero ha0, primePowerCost_prime hp]
    have hA := ih ha0
    by_cases hp2 : p = 2
    · subst p
      have hc' : primePowerCost (2*a) = primePowerCost a+1 := by omega
      rcases hA with he | ⟨e,he,hce⟩ | hlt
      · left
        rw [hc',pow_succ,← he]
        exact Nat.mul_comm _ _
      · right; left
        refine ⟨e+1,?_ ,?_⟩
        · rw [he,pow_succ]
          ac_rfl
        · omega
      · right; right
        rw [hc',pow_succ]
        calc
          4*(2*a) = 2*(4*a) := by ac_rfl
          _ < 2*(3*2^(primePowerCost a)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
          _ = 3*(2^(primePowerCost a)*2) := by ac_rfl
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rcases hA with he | hshape | hlt
      · by_cases hpEq : p = 3
        · subst p
          right; left
          exact ⟨primePowerCost a, congrArg (fun x => 3*x) he, by omega⟩
        · right; right
          have hp4 : 4≤p := by omega
          have hstrict := largeFactor_strict p hp4
          have hpos : 0 < 2^(primePowerCost a) := Nat.two_pow_pos _
          rw [hc,pow_add]
          calc
            4*(p*a) = (4*p)*2^(primePowerCost a) := by rw [← he]; ac_rfl
            _ < (3*2^(p-1))*2^(primePowerCost a) :=
              Nat.mul_lt_mul_of_pos_right hstrict hpos
            _ = 3*(2^(p-1)*2^(primePowerCost a)) := by ac_rfl
      · obtain ⟨e,he,hce⟩ := hshape
        have heq : 4*a = 3*2^(primePowerCost a) := by
          rw [hce,pow_add,he]
          norm_num
          ac_rfl
        right; right
        rw [hc,pow_add]
        calc
          4*(p*a) = p*(4*a) := by ac_rfl
          _ = p*(3*2^(primePowerCost a)) := by rw [heq]
          _ < 2^(p-1)*(3*2^(primePowerCost a)) :=
            Nat.mul_lt_mul_of_pos_right (primeFactor_strict p hp3)
              (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
          _ = 3*(2^(p-1)*2^(primePowerCost a)) := by ac_rfl
      · right; right
        rw [hc,pow_add]
        calc
          4*(p*a) = p*(4*a) := by ac_rfl
          _ < p*(3*2^(primePowerCost a)) :=
            Nat.mul_lt_mul_of_pos_left hlt hp.pos
          _ ≤ 2^(p-1)*(3*2^(primePowerCost a)) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt (primeFactor_strict p hp3))
          _ = 3*(2^(p-1)*2^(primePowerCost a)) := by ac_rfl

theorem nonbinaryCost_bound {N : ℕ} (hN : N≠0) (hn : ∀ e, N≠2^e) :
    4*N ≤ 3*2^(primePowerCost N) := by
  rcases primePowerCost_shape N hN with h | ⟨e,he,hce⟩ | h
  · exact False.elim (hn _ h)
  · rw [hce,pow_add,he]
    norm_num
    omega
  · exact Nat.le_of_lt h

/-- (prod) once Simpson's cost bound is known. -/
theorem maximum_period_bound {N k : ℕ} (hN : N≠0) (hn : ∀ e,N≠2^e)
    (hk : 3 ≤ k) (hc : primePowerCost N ≤ k-1) :
    N ≤ 3*2^(k-3) := by
  have h := nonbinaryCost_bound hN hn
  have hp : 2^(primePowerCost N) ≤ (2:ℕ)^(k-1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc
  have hh := h.trans (Nat.mul_le_mul_left 3 hp)
  rw [show k-1=(k-3)+2 by omega,pow_add] at hh
  norm_num at hh
  omega

/-- Literal finite roster V_k from the manuscript. -/
def costUniverse (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2^(k-1))).filter fun n => primePowerCost n ≤ k-1

theorem mem_costUniverse (k n : ℕ) :
    n ∈ costUniverse k ↔ 2 ≤ n ∧ primePowerCost n ≤ k-1 := by
  simp only [costUniverse,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h,_⟩,hc⟩
    exact ⟨h,hc⟩
  · rintro ⟨h,hc⟩
    refine ⟨⟨h,(le_two_pow_primePowerCost n).trans ?_⟩,hc⟩
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc

end Erdos1189
