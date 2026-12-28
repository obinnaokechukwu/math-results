module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Order.Monoid.NatCast
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! # Explicit elementary exponential dominance for the general d choice.
Instead of assuming a limiting statement or evaluating astronomical
parameters, choose d=8·2^r symbolically. For any fixed polynomial bound
C·d^k and any finite lower threshold, some such d satisfies
C·d^k≤2^(d/8). This suffices to make the fixed-data error bounds
(9)–(13) and the marked-reservation side conditions simultaneous. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth

theorem nat_le_two_pow (r : ℕ) : r≤2^r := by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
    omega

theorem square_le_two_pow (r : ℕ) (hr : 4≤r) : r*r≤2^r := by
  induction r,hr using Nat.le_induction with
  | base=>decide
  | succ n hn ih=>
    rw [pow_succ]
    calc
      (n+1)*(n+1) = n*n+2*n+1 := by ring
      _ ≤ (n*n)*2 := by
        have h4n : 4*n≤n*n := Nat.mul_le_mul_right n hn
        omega
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih

/-- A single symbolic parameter dominates fixed polynomial growth and
can exceed any finite lower limit without a giant numeral computation. -/
theorem choose_large_d (C k n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ 8≤d ∧ 8∣d ∧ C*d^k≤2^(d/8) := by
  let r := C+4*k+n₀+4
  let d := 8*2^r
  have hr : 4≤r := by dsimp [r]; omega
  have hn : n₀≤r := by dsimp [r]; omega
  have hrp := nat_le_two_pow r
  have hpos : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
  have hC : C+3*k≤r := by dsimp [r]; omega
  have hk : k+1≤r := by dsimp [r]; omega
  have he : C+(3+r)*k≤r*r := by
    calc
      _ = C+3*k+r*k := by rw [Nat.add_mul,Nat.add_assoc]
      _ ≤ r+r*k := Nat.add_le_add_right hC _
      _ = r*(k+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ r*r := Nat.mul_le_mul_left _ hk
  have he' := he.trans (square_le_two_pow r hr)
  have hdv : d/8=2^r := by dsimp [d]; omega
  refine ⟨d,?_,?_,⟨2^r,rfl⟩,?_⟩
  · dsimp [d]; omega
  · dsimp [d]; omega
  · calc
      C*d^k ≤ 2^C*d^k := Nat.mul_le_mul_right _ (nat_le_two_pow C)
      _ = 2^(C+(3+r)*k) := by
        dsimp [d]
        rw [show (8:ℕ)=2^3 from rfl,←pow_add,←pow_mul,←pow_add]
      _ ≤ 2^(2^r) := Nat.pow_le_pow_right (by decide) he'
      _ = _ := by rw [hdv]

end DoubleCritical.ExplicitGrowth
