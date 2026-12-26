module

public import Init

@[expose] public section

namespace FairPrefixMasks

inductive Mask : Nat → Type
  | leaf : Bool → Mask 0
  | fork : Mask n → Mask n → Mask (n + 1)

def count : Mask n → Nat
  | .leaf b => if b then 1 else 0
  | .fork l r => count l + count r

def eval : Mask n → (Nat → Bool) → Nat → Bool
  | .leaf b, _, _ => b
  | .fork l r, x, i =>
      if x i then eval r x (i + 1) else eval l x (i + 1)

def fill (b : Bool) : (n : Nat) → Mask n
  | 0 => .leaf b
  | n + 1 => .fork (fill b n) (fill b n)

theorem eval_fill (b : Bool) (n : Nat) (x : Nat → Bool) (i : Nat) :
    eval (fill b n) x i = b := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [fill, eval, ih]

theorem eval_congr (m : Mask n) (x y : Nat → Bool) (i : Nat)
    (h : ∀ j, j < n → x (i + j) = y (i + j)) :
    eval m x i = eval m y i := by
  induction m generalizing i with
  | leaf b => rfl
  | @fork n l r ihl ihr =>
    have head : x i = y i := by simpa using h 0 (Nat.zero_lt_succ n)
    have tail : ∀ j, j < n → x (i + 1 + j) = y (i + 1 + j) := by
      intro j hj
      have eq : i + 1 + j = i + (j + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [eq]
      exact h (j + 1) (Nat.succ_lt_succ hj)
    simp only [eval, head, ihl (i + 1) tail, ihr (i + 1) tail]

def refineOne : Mask n → Mask (n + 1)
  | .leaf b => .fork (.leaf b) (.leaf b)
  | .fork l r => .fork (refineOne l) (refineOne r)

theorem count_refineOne (m : Mask n) :
    count (refineOne m) = count m * 2 := by
  induction m with
  | leaf b => simp [refineOne, count, Nat.mul_two]
  | fork l r hl hr =>
      simp only [refineOne, count, hl, hr, Nat.add_mul]

theorem eval_refineOne (m : Mask n) (x : Nat → Bool) (i : Nat) :
    eval (refineOne m) x i = eval m x i := by
  induction m generalizing i with
  | leaf b => simp [refineOne, eval]
  | fork l r hl hr => simp [refineOne, eval, hl, hr]

def pad (m : Mask n) : (extra : Nat) → Mask (n + extra)
  | 0 => m
  | extra + 1 => refineOne (pad m extra)

theorem eval_pad (m : Mask n) (extra : Nat) (x : Nat → Bool) (i : Nat) :
    eval (pad m extra) x i = eval m x i := by
  induction extra with
  | zero => rfl
  | succ e ih => rw [pad, eval_refineOne, ih]

theorem count_pad (m : Mask n) (extra : Nat) :
    count (pad m extra) = count m * 2 ^ extra := by
  induction extra with
  | zero => simp [pad]
  | succ e ih => rw [pad, count_refineOne, ih, Nat.pow_succ, Nat.mul_assoc]

def castDepth (h : n = N) (m : Mask n) : Mask N := h ▸ m

theorem count_castDepth (h : n = N) (m : Mask n) :
    count (castDepth h m) = count m := by cases h; rfl

theorem eval_castDepth (h : n = N) (m : Mask n) (x : Nat → Bool) (i : Nat) :
    eval (castDepth h m) x i = eval m x i := by cases h; rfl

def liftTo (h : n ≤ N) (m : Mask n) : Mask N :=
  castDepth (Nat.add_sub_of_le h) (pad m (N - n))

theorem count_liftTo (h : n ≤ N) (m : Mask n) :
    count (liftTo h m) = count m * 2 ^ (N - n) := by
  rw [liftTo, count_castDepth, count_pad]

theorem eval_liftTo (h : n ≤ N) (m : Mask n) (x : Nat → Bool) (i : Nat) :
    eval (liftTo h m) x i = eval m x i := by
  rw [liftTo, eval_castDepth, eval_pad]

def prefixMask (s : Nat → Bool) : (n i : Nat) → Mask n
  | 0, _ => .leaf true
  | n + 1, i =>
      if s i then .fork (fill false n) (prefixMask s n (i + 1))
      else .fork (prefixMask s n (i + 1)) (fill false n)

theorem eval_prefixMask (s x : Nat → Bool) (n i : Nat) :
    eval (prefixMask s n i) x i = true ↔
      ∀ j, j < n → x (i + j) = s (i + j) := by
  induction n generalizing i with
  | zero => simp [prefixMask, eval]
  | succ n ih =>
    have splitPrefix :
        (∀ j, j < n + 1 → x (i + j) = s (i + j)) ↔
          x i = s i ∧ ∀ j, j < n → x (i + 1 + j) = s (i + 1 + j) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h 0 (Nat.zero_lt_succ n)
        · intro j hj
          have eq : i + 1 + j = i + (j + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 j]
          rw [eq]
          exact h (j + 1) (Nat.succ_lt_succ hj)
      · intro ⟨hHead, hTail⟩ j hj
        cases j with
        | zero => simpa using hHead
        | succ j =>
          have eq : i + 1 + j = i + (j + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 j]
          rw [← eq]
          exact hTail j (Nat.lt_of_succ_lt_succ hj)
    rw [splitPrefix]
    cases hs : s i <;> cases hx : x i <;>
      simp [prefixMask, eval, hs, hx, eval_fill, ih]

def agree : Mask n → Mask n → Mask n
  | .leaf a, .leaf b => .leaf (a && b)
  | .fork l r, .fork u v => .fork (agree l u) (agree r v)

def remove : Mask n → Mask n → Mask n
  | .leaf a, .leaf b => .leaf (a && !b)
  | .fork l r, .fork u v => .fork (remove l u) (remove r v)

theorem eval_agree (m p : Mask n) (x : Nat → Bool) (i : Nat) :
    eval (agree m p) x i = (eval m x i && eval p x i) := by
  induction m generalizing i with
  | leaf a => cases p; rfl
  | fork l r hl hr =>
    cases p with
    | fork u v => cases hx : x i <;> simp [agree, eval, hx, hl, hr]

theorem eval_remove (m p : Mask n) (x : Nat → Bool) (i : Nat) :
    eval (remove m p) x i = (eval m x i && !(eval p x i)) := by
  induction m generalizing i with
  | leaf a => cases p; rfl
  | fork l r hl hr =>
    cases p with
    | fork u v => cases hx : x i <;> simp [remove, eval, hx, hl, hr]

theorem count_cut (m p : Mask n) :
    count (agree m p) + count (remove m p) = count m := by
  induction m with
  | leaf a =>
    cases p with
    | leaf b => cases a <;> cases b <;> decide
  | fork l r hl hr =>
    cases p with
    | fork u v =>
      simp only [agree, remove, count]
      calc
        _ = (count (agree l u) + count (remove l u)) +
            (count (agree r v) + count (remove r v)) := by
              simp only [Nat.add_left_comm, Nat.add_comm]
        _ = count l + count r := by rw [hl u, hr v]

theorem commonPrefixCut (m : Mask n) (s : Nat → Bool) (d : Nat) :
    ∃ a b : Mask (max n d),
      (∀ x : Nat → Bool,
        eval a x 0 = (eval m x 0 && eval (prefixMask s d 0) x 0) ∧
        eval b x 0 = (eval m x 0 && !(eval (prefixMask s d 0) x 0))) ∧
      count a + count b = count m * 2 ^ (max n d - n) := by
  let m' := liftTo (Nat.le_max_left n d) m
  let p' := liftTo (Nat.le_max_right n d) (prefixMask s d 0)
  refine ⟨agree m' p', remove m' p', ?_, ?_⟩
  · intro x
    simp only [eval_agree, eval_remove, m', p', eval_liftTo, and_self]
  · rw [count_cut]
    exact count_liftTo (Nat.le_max_left n d) m

end FairPrefixMasks
