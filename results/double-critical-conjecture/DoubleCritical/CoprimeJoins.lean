module

public import DoubleCritical.HeadlineFromBase
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! # §7.2 coprime join arithmetic.
Cones are sufficient for the first headline, but add universal vertices.
To keep no universal vertices, the manuscript uses two consecutive
extension dimensions, a=wT+1 and b=(w+1)T+1. They are coprime. The
finite numerical semigroup theorem supplies nonnegative multiplicities
for every k≥(a-1)b. The following conditional closure uses actual
join graphs; it does not assume the two base constructions exist. -/

@[expose] public section
namespace DoubleCritical

def NoUniversalCounterexampleAt (k : ℕ) : Prop :=
  ∃ n : ℕ,∃ G : SimpleGraph (Fin n),IsDoubleCritical G ∧ G≠⊤ ∧
    chi G=k ∧ ∀ x : Fin n,¬G.IsUniversal x

theorem consecutive_dimensions_coprime (w T : ℕ) :
    Nat.Coprime (w*T+1) ((w+1)*T+1) := by
  have he : (w+1)*T+1=T+(w*T+1) := by ring
  rw [he,Nat.coprime_add_self_right,Nat.coprime_comm]
  simp

/-- Mathlib's elementary finite semigroup result is stronger than the
paper's threshold; here retain the paper's literal (a−1)b bound. -/
theorem consecutive_dimensions_representation (w T k : ℕ)
    (hk : (w*T+1-1)*((w+1)*T+1)≤k) :
    ∃ i j : ℕ,i*(w*T+1)+j*((w+1)*T+1)=k := by
  let a := w*T+1
  let b := (w+1)*T+1
  have hc : Nat.Coprime a b := consecutive_dimensions_coprime w T
  apply Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b k (by rw [hc.gcd_eq_one]; exact one_dvd _)
  have hpred : a.pred*b.pred≤(a-1)*b := by
    rw [Nat.pred_eq_sub_one]
    exact Nat.mul_le_mul_left _ (Nat.pred_le _)
  exact hpred.trans hk

theorem no_universal_counterexample_join {a b : ℕ}
    (ha : NoUniversalCounterexampleAt a) (hb : NoUniversalCounterexampleAt b) :
    NoUniversalCounterexampleAt (a+b) := by
  obtain ⟨n,G,hG,hGn,hGa,hGu⟩ := ha
  obtain ⟨m,H,hH,hHn,hHb,hHu⟩ := hb
  have hDC := doubleCritical_join G H hG hH
  have hn : join G H≠⊤ := fun he=>hGn ((join_complete_iff G H).mp he).1
  have hk : chi (join G H)=a+b := by rw [chi_join,hGa,hHb]
  apply relabel_counterexample_no_universal (join G H) (a+b) hDC hn hk
  intro x
  cases x with
  | inl x => exact fun hu=>hGu x ((join_universal_left G H x).mp hu)
  | inr x => exact fun hu=>hHu x ((join_universal_right G H x).mp hu)

theorem no_universal_positive_multiples (a : ℕ) (ha : NoUniversalCounterexampleAt a) :
    ∀ n : ℕ,NoUniversalCounterexampleAt ((n+1)*a) := by
  intro n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have he := no_universal_counterexample_join ih ha
    simpa only [Nat.succ_eq_add_one,Nat.add_mul,one_mul] using he

theorem no_universal_nontrivial_combination (a b i j : ℕ)
    (ha : NoUniversalCounterexampleAt a) (hb : NoUniversalCounterexampleAt b)
    (hij : 0 < i + j) : NoUniversalCounterexampleAt (i*a+j*b) := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simpa only [Nat.zero_mul,Nat.zero_add,Nat.succ_eq_add_one] using
        no_universal_positive_multiples b hb j
  | succ i =>
    cases j with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero,Nat.succ_eq_add_one] using
        no_universal_positive_multiples a ha i
    | succ j => exact no_universal_counterexample_join (no_universal_positive_multiples a ha i) (no_universal_positive_multiples b hb j)

/-- All sufficiently large chromatic numbers admit no-universal
counterexamples, *conditional* on the two exact base graphs constructed
in the preceding sections. The positive threshold excludes zero joins. -/
theorem no_universal_above_join_threshold (w T : ℕ) (hw : 0<w) (hT : 0<T)
    (ha : NoUniversalCounterexampleAt (w*T+1))
    (hb : NoUniversalCounterexampleAt ((w+1)*T+1)) :
    ∀ k : ℕ,(w*T+1-1)*((w+1)*T+1)≤k→NoUniversalCounterexampleAt k := by
  intro k hk
  obtain ⟨i,j,hij⟩ := consecutive_dimensions_representation w T k hk
  have hp : 0<(w*T+1-1)*((w+1)*T+1) := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_pos (Nat.mul_pos hw hT) (Nat.zero_lt_succ _)
  have hpos : 0 < i + j := by
    by_contra hn
    have hi : i=0 := by omega
    have hj : j=0 := by omega
    simp [hi,hj] at hij
    omega
  rw [←hij]
  exact no_universal_nontrivial_combination _ _ i j ha hb hpos

end DoubleCritical
