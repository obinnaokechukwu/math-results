module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.ModEq
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The zero-indexed genuine base-p digit; the concrete model uses
coordinate (p,j+1) for this digit j. -/
def natDigit (p j x:ℕ) : ℕ := x/p^j%p

theorem natDigit_lt {p:ℕ} (hp:0<p) (j x:ℕ) : natDigit p j x<p :=
  Nat.mod_lt _ hp

/-- Exact decomposition of the next prime-power residue into its
previous prefix and the next genuine base-p digit. -/
theorem nat_mod_pow_succ (p e x:ℕ) :
    x%p^(e+1)=x%p^e+p^e*natDigit p e x := by
  unfold natDigit
  rw [pow_succ]
  have h:=Nat.mod_add_div (x%(p^e*p)) (p^e)
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (p^e) p),Nat.mod_mul_right_div_self] at h
  exact h.symm

theorem nat_modEq_pow_digit {p e x y:ℕ} (h:Nat.ModEq (p^e) x y) {j:ℕ} (hj:j<e) :
    natDigit p j x=natDigit p j y := by
  have hsmall:=h.of_dvd (pow_dvd_pow p (Nat.succ_le_of_lt hj))
  change x%p^(j+1)=y%p^(j+1) at hsmall
  rw [pow_succ] at hsmall
  have he:=congrArg (fun n:ℕ=>n/p^j) hsmall
  simpa only [natDigit,Nat.mod_mul_right_div_self] using he

/-- Equality of every genuine digit of a prefix is equivalent to
congruence modulo its full prime power. -/
theorem nat_modEq_pow_iff_digits (p e x y:ℕ) :
    Nat.ModEq (p^e) x y ↔ ∀ j<e,natDigit p j x=natDigit p j y := by
  constructor
  · intro h j hj
    exact nat_modEq_pow_digit h hj
  · induction e with
    | zero=>intro _;exact Nat.modEq_one
    | succ e ih=>
      intro h
      have hprev:=ih (fun j hj=>h j (Nat.lt_succ_of_lt hj))
      change x%p^e=y%p^e at hprev
      change x%p^(e+1)=y%p^(e+1)
      simp only [nat_mod_pow_succ]
      rw [hprev,h e (Nat.lt_succ_self e)]

/-- Every finite list of valid base-p symbols gives an actual natural
representative strictly below p^e. -/
theorem natDigits_realize (p:ℕ) (hp:0<p) (e:ℕ) (f:ℕ→ℕ)
    (hf:∀ j<e,f j<p) :
    ∃ x:ℕ,x<p^e ∧ ∀ j<e,natDigit p j x=f j := by
  induction e with
  | zero=>exact ⟨0,by simp,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
  | succ e ih=>
    obtain ⟨x,hx,hDigits⟩:=ih (fun j hj=>hf j (Nat.lt_succ_of_lt hj))
    have hpw:0<p^e:=pow_pos hp _
    have htop:f e<p:=hf e (Nat.lt_succ_self e)
    let n:=x+p^e*f e
    have hn:n<p^(e+1):=by
      calc
        n<p^e+p^e*f e:=Nat.add_lt_add_right hx _
        _=p^e*(f e+1):=by rw [Nat.mul_succ,Nat.add_comm]
        _≤p^e*p:=Nat.mul_le_mul_left _ (Nat.succ_le_of_lt htop)
        _=p^(e+1):=(pow_succ p e).symm
    refine ⟨n,hn,?_⟩
    intro j hj
    by_cases he:j=e
    · subst j
      unfold n natDigit
      rw [Nat.add_mul_div_left _ _ hpw,Nat.div_eq_of_lt hx,Nat.zero_add,Nat.mod_eq_of_lt htop]
    · have hj':j<e:=by omega
      have hm:Nat.ModEq (p^e) n x:=Nat.add_mul_mod_self_left x (p^e) (f e)
      exact (nat_modEq_pow_digit hm hj').trans (hDigits j hj')

/-- Testing each full prime-power factor of a positive modulus is
equivalent to testing that modulus itself. -/
theorem nat_modEq_primeFactors (n x y:ℕ) (hn:n≠0) :
    Nat.ModEq n x y↔∀ p∈n.primeFactors,Nat.ModEq (p^n.factorization p) x y := by
  constructor
  · intro h p hp
    exact h.of_dvd (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr (le_refl _))
  · intro h
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    let d:=((y:ℤ)-(x:ℤ)).natAbs
    by_cases hd:d=0
    · rw [show ((y:ℤ)-(x:ℤ)).natAbs=d from rfl,hd]
      exact dvd_zero _
    · change n∣d
      apply (Nat.factorization_le_iff_dvd hn hd).mp
      intro p
      by_cases hp:p∈n.primeFactors
      · have hh:=h p hp
        have hv:(p^n.factorization p :ℕ)∣d:=by
          change (p^n.factorization p :ℕ)∣((y:ℤ)-(x:ℤ)).natAbs
          exact (Int.natCast_dvd).mp (Nat.modEq_iff_dvd.mp hh)
        exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hd).mp hv
      · have hz:n.factorization p=0:=by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hp
        rw [hz]
        exact Nat.zero_le _

end Erdos1189
