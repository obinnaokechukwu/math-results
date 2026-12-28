module

public import DoubleCritical.ExponentialDominance
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Two consecutive outer dimensions, with the genuine line-count strict
inequality in both, chosen from the same finite target cardinality. -/

@[expose] public section
namespace DoubleCritical.Cube

theorem exists_consecutive_cube_dimensions_for_targets (a : ℕ) :
    ∃ w : ℕ,3≤w ∧ 2*w*a<2^(w-1) ∧ 2*(w+1)*a<2^w := by
  let r := 4*a+4
  let w := r+1
  have hr : 4≤r := by dsimp [r]; omega
  have hpos : 0<r := by omega
  have hw : w≤2*r := by dsimp [w]; omega
  have hl : 4*a<r := by dsimp [r]; omega
  have hfirst : 2*w*a<2^r := by
    calc
      2*w*a = w*(2*a) := by ring
      _ ≤ (2*r)*(2*a) := Nat.mul_le_mul_right _ hw
      _ = r*(4*a) := by ring
      _ < r*r := Nat.mul_lt_mul_of_pos_left hl hpos
      _ ≤ 2^r := ExplicitGrowth.square_le_two_pow r hr
  have hnext : w+1≤2*w := by dsimp [w]; omega
  refine ⟨w,by dsimp [w]; omega,?_,?_⟩
  · have he : w-1=r := by dsimp [w]
    rw [he]
    exact hfirst
  · calc
      2*(w+1)*a = (w+1)*(2*a) := by ring
      _ ≤ (2*w)*(2*a) := Nat.mul_le_mul_right _ hnext
      _ = 2*(2*w*a) := by ring
      _ < 2*2^r := Nat.mul_lt_mul_of_pos_left hfirst (by decide)
      _ = 2^w := by
        change 2*2^r=2^(r+1)
        exact (Nat.mul_comm 2 (2^r)).trans (pow_succ 2 r).symm

end DoubleCritical.Cube
