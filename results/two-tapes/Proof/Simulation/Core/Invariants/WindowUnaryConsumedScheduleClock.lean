module

public import WindowUnaryConsumedScheduleCore

@[expose] public section

namespace TwoTapes.Physical.Preparation

theorem unaryCountSizeBound (s : Nat) : s≤2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    have pos := Nat.two_pow_pos s
    omega

theorem unaryCountPowMonotone {i j : Nat} (inc : i≤j) : 2^i≤2^j := by
  have difference : i+(j-i)=j := by omega
  rw [← difference,Nat.pow_add]
  have pos : 1≤2^(j-i) := Nat.two_pow_pos _
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^i) pos

theorem unaryCountNextWidth {j s : Nat} (before : j<s) : 2 * 2^j≤2^s := by
  have h : 2^(j+1)≤2^s := unaryCountPowMonotone (by omega)
  rwa [Nat.pow_succ,Nat.mul_comm (2^j) 2] at h

theorem unaryCountEpochAtFormula (s j : Nat) :
    unaryCountEpochAt s j = 2*s + unaryCountMarkClock j + (5*(2^j-1)+j) := by
  induction j with
  | zero => simp [unaryCountEpochAt,unaryCountMarkClock]
  | succ j ih =>
    change unaryCountEpochAt s j + ((2*j+2)+(5*2^j+1)) =
      2*s + (unaryCountMarkClock j + (2*j+2)) + (5*(2^(j+1)-1)+(j+1))
    rw [ih,Nat.pow_succ]
    have pos := Nat.two_pow_pos j
    omega

theorem unaryCountCompleteClock (s : Nat) :
    unaryCountCompleteAt s = s*s+5*s+(5*(2^s-1)+s) ∧ unaryCountCompleteAt s≤12*(2^s) := by
  have pause : unaryCountOverhead s≤6*(2^s) := unaryCountOverheadBound s
  have form := unaryCountOverheadFormula s
  have width := unaryCountSizeBound s
  have sum : unaryCountCompleteAt s=unaryCountOverhead s+(5*(2^s-1)+s) := by
    unfold unaryCountCompleteAt unaryCountOverhead
    rw [unaryCountEpochAtFormula]
    omega
  exact ⟨sum.trans (by rw [form]),by rw [sum]; omega⟩

end TwoTapes.Physical.Preparation
