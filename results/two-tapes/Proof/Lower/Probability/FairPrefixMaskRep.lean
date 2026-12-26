module

public import FairPrefixMasks

@[expose] public section

namespace FairPrefixMasks

def prependBit (b : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => x i

theorem eval_prepend_tail (m : Mask n) (b : Bool) (x : Nat → Bool)
    (i : Nat) :
    eval m (prependBit b x) (i + 1) = eval m x i := by
  induction m generalizing i with
  | leaf a => rfl
  | fork l r hl hr =>
    simp only [eval, prependBit, hl, hr]

theorem eval_fork_prepend_false (l r : Mask n) (x : Nat → Bool) :
    eval (.fork l r) (prependBit false x) 0 = eval l x 0 := by
  change eval l (prependBit false x) 1 = eval l x 0
  exact eval_prepend_tail l false x 0

theorem eval_fork_prepend_true (l r : Mask n) (x : Nat → Bool) :
    eval (.fork l r) (prependBit true x) 0 = eval r x 0 := by
  change eval r (prependBit true x) 1 = eval r x 0
  exact eval_prepend_tail r true x 0

theorem mask_ext_eval (m p : Mask n)
    (h : ∀ x : Nat → Bool, eval m x 0 = eval p x 0) : m = p := by
  induction m with
  | leaf a =>
    cases p with
    | leaf b =>
      have hab : a = b := h (fun _ => false)
      cases hab
      rfl
  | fork l r hl hr =>
    cases p with
    | fork u v =>
      have hlu : l = u := hl u (fun x => by
        simpa only [eval_fork_prepend_false] using h (prependBit false x))
      have hrv : r = v := hr v (fun x => by
        simpa only [eval_fork_prepend_true] using h (prependBit true x))
      rw [hlu, hrv]

theorem commonRep (m : Mask n) (p : Mask d)
    (h : ∀ x : Nat → Bool, eval m x 0 = eval p x 0) :
    liftTo (Nat.le_max_left n d) m =
      liftTo (Nat.le_max_right n d) p := by
  apply mask_ext_eval
  intro x
  rw [eval_liftTo, eval_liftTo]
  exact h x

theorem count_rep_mul_pow (m : Mask n) (p : Mask d)
    (h : ∀ x : Nat → Bool, eval m x 0 = eval p x 0) :
    count m * 2 ^ d = count p * 2 ^ n := by
  have up {a b : Nat} (m₀ : Mask a) (p₀ : Mask b) (hab : a ≤ b)
      (he : ∀ x : Nat → Bool, eval m₀ x 0 = eval p₀ x 0) :
      count m₀ * 2 ^ b = count p₀ * 2 ^ a := by
    have same : liftTo hab m₀ = p₀ := by
      apply mask_ext_eval
      intro x
      rw [eval_liftTo]
      exact he x
    have hc : count m₀ * 2 ^ (b - a) = count p₀ := by
      rw [← count_liftTo hab m₀, same]
    calc
      count m₀ * 2 ^ b =
          count m₀ * 2 ^ ((b - a) + a) := by rw [Nat.sub_add_cancel hab]
      _ = (count m₀ * 2 ^ (b - a)) * 2 ^ a := by
        rw [Nat.pow_add, Nat.mul_assoc]
      _ = count p₀ * 2 ^ a := by rw [hc]
  cases Nat.le_total n d with
  | inl hnd => exact up m p hnd h
  | inr hdn => exact (up p m hdn (fun x => (h x).symm)).symm

end FairPrefixMasks
