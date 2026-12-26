module

public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

namespace FairSquareIndex

/-- Visit the last column and last row of each square exactly once. -/
def encode (i j : Nat) : Nat :=
  if i ≤ j then j*j + j+i else i*i+j

def decode (t : Nat) : Nat × Nat :=
  let s := Nat.sqrt t
  let r := t-s*s
  if r < s then (s,r) else (r-s,s)

private theorem sq_succ (s : Nat) : (s+1)*(s+1) = s*s+s+s+1 := by
  simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc]

private theorem sqrt_eq_of_window {t s : Nat} (lo : s*s ≤ t)
    (hi : t < (s+1)*(s+1)) : Nat.sqrt t = s := by
  have lo' := Nat.sqrt_le t
  have hi' := Nat.lt_succ_sqrt t
  have a : Nat.sqrt t ≤ s := by
    by_cases h : Nat.sqrt t ≤ s
    · exact h
    · have step : s+1 ≤ Nat.sqrt t := by omega
      have sq := Nat.mul_le_mul step step
      omega
  have b : s ≤ Nat.sqrt t := by
    by_cases h : s ≤ Nat.sqrt t
    · exact h
    · have step : Nat.succ (Nat.sqrt t) ≤ s := by omega
      have sq : Nat.succ (Nat.sqrt t) * Nat.succ (Nat.sqrt t) ≤ s*s :=
        Nat.mul_le_mul step step
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans sq lo)) hi')
  exact Nat.le_antisymm a b

theorem encode_decode (t : Nat) : encode (decode t).1 (decode t).2 = t := by
  let s := Nat.sqrt t
  let r := t-s*s
  have hlo : s*s ≤ t := Nat.sqrt_le t
  have hhi : t < (s+1)*(s+1) := Nat.lt_succ_sqrt t
  rw [sq_succ] at hhi
  have hr : r ≤ s+s := by dsimp [r]; omega
  have total : s*s+r = t := by dsimp [r]; omega
  change (encode (if r<s then (s,r) else (r-s,s)).1
    (if r<s then (s,r) else (r-s,s)).2) = t
  by_cases h : r < s
  · rw [ite_eq_left h]
    have hs : ¬ s ≤ r := by omega
    simp only [encode, ite_eq_right hs]
    exact total
  · rw [ite_eq_right h]
    have hs : r-s ≤ s := by omega
    simp only [encode, ite_eq_left hs]
    omega

theorem decode_encode (i j : Nat) : decode (encode i j) = (i,j) := by
  by_cases h : i ≤ j
  · rw [encode, ite_eq_left h]
    have low : j*j ≤ j*j+j+i := by omega
    have high : j*j+j+i < (j+1)*(j+1) := by rw [sq_succ]; omega
    have center : Nat.sqrt (j*j+j+i) = j := sqrt_eq_of_window low high
    unfold decode
    simp only [center]
    have rem : j*j+j+i-j*j = j+i := by omega
    rw [rem]
    have notLow : ¬ j+i<j := by omega
    rw [ite_eq_right notLow]
    congr
    omega
  · rw [encode, ite_eq_right h]
    have low : i*i ≤ i*i+j := by omega
    have high : i*i+j < (i+1)*(i+1) := by rw [sq_succ]; omega
    have center : Nat.sqrt (i*i+j) = i := sqrt_eq_of_window low high
    unfold decode
    simp only [center]
    have rem : i*i+j-i*i = j := by omega
    rw [rem]
    have lowRow : j < i := by omega
    rw [ite_eq_left lowRow]

theorem decode_injective {t u : Nat} (h : decode t = decode u) : t = u := by
  calc
    t = encode (decode t).1 (decode t).2 := (encode_decode t).symm
    _ = encode (decode u).1 (decode u).2 := congrArg (fun p : Nat × Nat => encode p.1 p.2) h
    _ = u := encode_decode u

theorem decode_square (t : Nat) :
    (decode t).1 ≤ Nat.sqrt t ∧ (decode t).2 ≤ Nat.sqrt t := by
  let s := Nat.sqrt t
  let r := t-s*s
  have hlo : s*s ≤ t := Nat.sqrt_le t
  have hhi : t < (s+1)*(s+1) := Nat.lt_succ_sqrt t
  rw [sq_succ] at hhi
  have hr : r ≤ s+s := by dsimp [r]; omega
  change (if r<s then (s,r) else (r-s,s)).1 ≤ s ∧
    (if r<s then (s,r) else (r-s,s)).2 ≤ s
  by_cases h : r < s
  · rw [ite_eq_left h]
    exact ⟨Nat.le_refl _, Nat.le_of_lt h⟩
  · rw [ite_eq_right h]
    exact ⟨by omega, Nat.le_refl _⟩

end FairSquareIndex
