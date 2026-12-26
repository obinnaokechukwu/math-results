module

public import FairPrefixMaskRep

@[expose] public section

namespace FairPrefixMasks

/-- Inclusion between represented events at a common depth pays the
mask-count inequality. Nothing measure-theoretic is used. -/
theorem count_le_of_eval_inclusion {n : Nat} (m p : Mask n)
    (incl : ∀ x : Nat → Bool, eval m x 0=true → eval p x 0=true) :
    count m≤count p := by
  have same : agree p m=m := by
    apply mask_ext_eval
    intro x
    rw [eval_agree]
    by_cases hasBit : eval m x 0=true
    · rw [hasBit,incl x hasBit]
      rfl
    · have off : eval m x 0=false := Bool.eq_false_iff.mpr hasBit
      rw [off,Bool.and_false]
  have parts := count_cut p m
  rw [same] at parts
  calc
    count m ≤ count m+count (remove p m) := Nat.le_add_right _ _
    _ = count p := parts

private theorem count_lift_cross {n d : Nat} (h : n≤d) (m : Mask n) :
    count m*2^d=count (liftTo h m)*2^n := by
  calc
    count m*2^d = count m*2^((d-n)+n) := by rw [Nat.sub_add_cancel h]
    _ = (count m*2^(d-n))*2^n := by rw [Nat.pow_add,Nat.mul_assoc]
    _ = count (liftTo h m)*2^n := by rw [count_liftTo]

/-- Exact dyadic order across unrelated sufficient prefix depths.
Read this as count(m)/2^n ≤ count(p)/2^d; the conclusion uses Nat only. -/
theorem count_cross_le_of_eval_inclusion {n d : Nat} (m : Mask n) (p : Mask d)
    (incl : ∀ x : Nat → Bool, eval m x 0=true → eval p x 0=true) :
    count m*2^d≤count p*2^n := by
  cases Nat.le_total n d with
  | inl h =>
    have inc : ∀ x : Nat → Bool, eval (liftTo h m) x 0=true → eval p x 0=true := by
      intro x yes
      rw [eval_liftTo] at yes
      exact incl x yes
    rw [count_lift_cross h m]
    exact Nat.mul_le_mul_right (2^n) (count_le_of_eval_inclusion (liftTo h m) p inc)
  | inr h =>
    have inc : ∀ x : Nat → Bool, eval m x 0=true → eval (liftTo h p) x 0=true := by
      intro x yes
      rw [eval_liftTo]
      exact incl x yes
    rw [count_lift_cross h p]
    exact Nat.mul_le_mul_right (2^d) (count_le_of_eval_inclusion m (liftTo h p) inc)

end FairPrefixMasks
