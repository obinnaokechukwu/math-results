module

public import WindowUnaryConsumedCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

theorem unaryCountMarkClockFormula (n : Nat) :
    unaryCountMarkClock n = n*n+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unaryCountMarkClock n + (2*n+2) = (n+1)*(n+1)+(n+1)
    rw [ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem unaryCountOverheadFormula (s : Nat) :
    unaryCountOverhead s = s*s + 5*s := by
  unfold unaryCountOverhead
  rw [unaryCountMarkClockFormula]
  omega

/-- Cost of authoring, scanning and rewinding the actual header:
no cost here is assigned to a doubling or to an s−u counter. -/
theorem unaryCountOverheadBound (s : Nat) :
    unaryCountOverhead s ≤ 6 * 2^s := by
  rw [unaryCountOverheadFormula]
  induction s with
  | zero => decide
  | succ n ih =>
    by_cases large : 2 ≤ n
    · rw [Nat.pow_succ]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    · have tiny : n = 0 ∨ n = 1 := by omega
      rcases tiny with h | h <;> subst n <;> decide

def unaryCountLiveSide (s j : Nat) : Bool := decide ((s+j)%2 = 1)

theorem unaryCountLiveSideStart (s : Nat) :
    unaryCountLiveSide s 0 = unaryCountSeedOnA s := by
  simp [unaryCountLiveSide, unaryCountSeedOnA]

theorem unaryCountLiveSideNext (s j : Nat) :
    unaryCountLiveSide s (j+1) = !(unaryCountLiveSide s j) := by
  have parity : (s+j)%2 = 0 ∨ (s+j)%2 = 1 := by omega
  rcases parity with even | odd
  · have next : (s+(j+1))%2 = 1 := by omega
    simp [unaryCountLiveSide,even,next]
  · have next : (s+(j+1))%2 = 0 := by omega
    simp [unaryCountLiveSide,odd,next]

theorem unaryCountLiveSideFinal (s : Nat) : unaryCountLiveSide s s = false := by
  have even : (s+s)%2 = 0 := by omega
  simp [unaryCountLiveSide,even]

end TwoTapes.Physical.Preparation
