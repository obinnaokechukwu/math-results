module

public import FairSquareIndex
public import FairRationalCutPrefixSplit

@[expose] public section

namespace FairPrefixMasks

open FairSquareIndex

private theorem ratPrefixCost_split (f : Nat → Rat) (m n : Nat) :
    ratPrefixCost f (m+n) =
      ratPrefixCost f m + ratPrefixCost (fun i => f (m+i)) n := by
  induction n with
  | zero =>
    change ratPrefixCost f m = ratPrefixCost f m + 0
    exact (Rat.add_zero _).symm
  | succ n ih =>
    have time : m+(n+1) = (m+n)+1 := (Nat.add_assoc m n 1).symm
    rw [time, ratPrefixCost_succ, ratPrefixCost_succ (fun i => f (m+i)), ih, Rat.add_assoc]

private theorem ratPrefixCost_congr_lt {f g : Nat → Rat} (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    ratPrefixCost f n = ratPrefixCost g n := by
  unfold ratPrefixCost
  have hfn : (fun i : Fin n => f i.val) = (fun i : Fin n => g i.val) :=
    funext (fun i => h i.val i.isLt)
  rw [hfn]

def ratSquareCost (w : Nat × Nat → Rat) (s : Nat) : Rat :=
  ratPrefixCost (fun i => ratPrefixCost (fun j => w (i,j)) s) s

/-- The shell has the s new-row positions, then the s+1 new-column
positions. The single corner belongs to the column. -/
theorem ratPrefixCost_flatten_square (w : Nat × Nat → Rat) (s : Nat) :
    ratPrefixCost (fun t => w (decode t)) (s*s) = ratSquareCost w s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let flat := fun t => w (decode t)
    let row := fun j => w (s,j)
    let col := fun i => w (i,s)
    have edge : (s+1)*(s+1) = s*s+s+(s+1) := by
      simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
    have rowPay : ratPrefixCost (fun j => flat (s*s+j)) s = ratPrefixCost row s := by
      apply ratPrefixCost_congr_lt
      intro j hj
      have sel : ¬ s ≤ j := Nat.not_le.mpr hj
      have code : encode s j = s*s+j := by rw [encode, ite_eq_right sel]
      change w (decode (s*s+j)) = w (s,j)
      rw [← code, decode_encode]
    have colPay : ratPrefixCost (fun i => flat (s*s+s+i)) (s+1) =
        ratPrefixCost col (s+1) := by
      apply ratPrefixCost_congr_lt
      intro i hi
      have sel : i ≤ s := Nat.le_of_lt_succ hi
      have code : encode i s = s*s+s+i := by rw [encode, ite_eq_left sel]
      change w (decode (s*s+s+i)) = w (i,s)
      rw [← code, decode_encode]
    have rows : (fun i => ratPrefixCost (fun j => w (i,j)) (s+1)) =
        (fun i => ratPrefixCost (fun j => w (i,j)) s + col i) :=
      funext (fun i => ratPrefixCost_succ (fun j => w (i,j)) s)
    have squarePay : ratSquareCost w (s+1) =
        (ratSquareCost w s + ratPrefixCost col s) + (ratPrefixCost row s + w (s,s)) := by
      unfold ratSquareCost
      calc
        _ = ratPrefixCost (fun i => ratPrefixCost (fun j => w (i,j)) (s+1)) s +
            ratPrefixCost (fun j => w (s,j)) (s+1) := ratPrefixCost_succ _ s
        _ = ratPrefixCost (fun i => ratPrefixCost (fun j => w (i,j)) s + col i) s +
            (ratPrefixCost row s + w (s,s)) := by rw [rows, ratPrefixCost_succ row]
        _ = _ := by rw [ratPrefixCost_add]
    change ratPrefixCost flat ((s+1)*(s+1)) = ratSquareCost w (s+1)
    calc
      ratPrefixCost flat ((s+1)*(s+1)) =
          (ratPrefixCost flat (s*s)+ratPrefixCost row s)+ratPrefixCost col (s+1) := by
        rw [edge, ratPrefixCost_split flat (s*s+s) (s+1), ratPrefixCost_split flat (s*s) s,
          rowPay, colPay]
      _ = (ratSquareCost w s + ratPrefixCost row s) + (ratPrefixCost col s + w (s,s)) := by
        rw [show ratPrefixCost flat (s*s) = ratSquareCost w s from ih, ratPrefixCost_succ col]
      _ = (ratSquareCost w s + ratPrefixCost col s) + (ratPrefixCost row s + w (s,s)) := by
        simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = ratSquareCost w (s+1) := squarePay.symm

/-- Same N×N bound as the remove-once route, now entirely via the paid
square-shell identity, with no duplicate bookkeeping or Fubini input. -/
theorem ratPrefixCost_flatten_le_square (w : Nat × Nat → Rat) (hw : ∀ q, 0 ≤ w q) (N : Nat) :
    ratPrefixCost (fun t => w (decode t)) N ≤
      ratPrefixCost (fun i => ratPrefixCost (fun j => w (i,j)) N) N := by
  have h : N ≤ N*N := by
    cases N with
    | zero => exact Nat.le_refl _
    | succ N =>
      have pos : 1 ≤ N+1 := Nat.succ_le_succ (Nat.zero_le N)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N+1) pos
  have paid := ratPrefixCost_mono (fun t => w (decode t)) (fun t => hw (decode t)) N (N*N) h
  rw [ratPrefixCost_flatten_square] at paid
  exact paid

end FairPrefixMasks
