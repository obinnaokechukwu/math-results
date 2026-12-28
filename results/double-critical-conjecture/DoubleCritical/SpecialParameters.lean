module

public import DoubleCritical.MarkedBlock
public import Mathlib.Tactic.Linarith

/-! # Discharging the marked-block large-d inequalities.
This is only §5.1's threshold, not the separate probability threshold
in §6. The explicit sufficient d is deliberately generous. -/

@[expose] public section

namespace DoubleCritical.SpecialForms

theorem square_le_three_pow (n : ℕ) : (n+4)^2≤3^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : (n+1+4)^2≤3*(n+4)^2 := by
      have he : 3*(n+4)^2=(n+1+4)^2+(2*n^2+14*n+23) := by ring
      rw [he]
      exact Nat.le_add_right _ _
    calc
      (n+1+4)^2≤3*(n+4)^2 := hstep
      _≤3*3^(n+3) := Nat.mul_le_mul_left _ ih
      _=3^(n+3)*3 := Nat.mul_comm _ _
      _=3^(n+3+1) := (pow_succ 3 (n+3)).symm
      _=3^(n+1+3) := congrArg (fun e : ℕ => 3^e) (by omega)
theorem linear_le_three_pow (n : ℕ) : n+4≤3^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,pow_succ]
    omega

theorem special_parameter_conditions (h k d : ℕ) (hh : 3≤h) (hd : 10*h+k+10≤d) :
    4≤d ∧ 2*h+k≤2*d+1 ∧ (6*d+4)*h≤3^(d-1) ∧
      6+k+3≤2*d+1 ∧ 3^(d-2)+3*h<3^(d-1)-h := by
  have hd4 : 4≤d := by omega
  have hsq := square_le_three_pow (d-4)
  have hlin := linear_le_three_pow (d-4)
  rw [show d-4+4=d by omega,show d-4+3=d-1 by omega] at hsq
  rw [show d-4+4=d by omega,show d-4+2=d-2 by omega] at hlin
  have hmul : (6*d+4)*h≤d^2 := calc
    (6*d+4)*h≤(10*d)*h := Nat.mul_le_mul_right _ (by omega)
    _=d*(10*h) := by ring
    _≤d*d := Nat.mul_le_mul_left _ (by omega)
    _=d^2 := by ring
  have hp : 3^(d-1)=3^(d-2)*3 := by rw [show d-1=d-2+1 by omega,pow_succ]
  exact ⟨hd4,by omega,hmul.trans hsq,by omega,by omega⟩

end DoubleCritical.SpecialForms
