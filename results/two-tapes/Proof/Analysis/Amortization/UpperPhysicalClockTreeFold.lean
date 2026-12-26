module
public import Init

@[expose] public section

namespace TwoTapes.Schedule

/-- An ordered finite sum without a Mathlib dependency. -/
def clockSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => clockSum f n + f n

theorem clockSum_mono (f g : Nat → Nat) (n : Nat)
    (h : ∀ i < n, f i ≤ g i) :
    clockSum f n ≤ clockSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      have hinit := ih (fun i hi => h i (by omega))
      have hfinal := h n (by omega)
      simp only [clockSum]
      omega

theorem clockSum_const_add (A : Nat) (f : Nat → Nat) (n : Nat) :
    clockSum (fun i => A + f i) n = n * A + clockSum f n := by
  induction n with
  | zero => simp only [clockSum, Nat.zero_mul, Nat.add_zero]
  | succ n ih =>
      simp only [clockSum, ih, Nat.succ_mul]
      omega

/-- Actual node data. Arity and uniform child width come from the
geometry; elapsed time is the actual stop clock minus begin clock.
The failure debit is data from this tree's own observed branch. -/
inductive ClockTree : Type
  | leaf (beginAt stopAt : Nat)
  | fork (beginAt stopAt L b : Nat) (failed : Bool) (kids : Fin b → ClockTree)

def ClockTree.elapsed : ClockTree → Nat
  | .leaf u v => v - u
  | .fork u v _ _ _ _ => v - u

def ClockTree.debit : ClockTree → Nat
  | .leaf _ _ => 0
  | .fork _ _ L b failed kids =>
      (if failed then b * L else 0) +
        clockSum (fun j => if hj : j < b then (kids ⟨j,hj⟩).debit else 0) b

/-- A geometry-indexed tree of one actual run. For each fork,
the exact local measured interval inequality has already been derived
from the parent-only clocks; no whole-tree invoice is required. -/
inductive ClockTree.Fits (C : Nat) : ClockTree → Nat → Nat → Prop
  | leaf (u v : Nat) (h : v - u ≤ C) : Fits C (.leaf u v) 1 0
  | fork (u v L b m H : Nat) (failed : Bool) (kids : Fin b → ClockTree)
      (width : L = b * m)
      (localClock : v - u ≤
        clockSum (fun j => if hj : j < b then (kids ⟨j,hj⟩).elapsed else 0) b +
          C * (L + if failed then b * L else 0))
      (recur : ∀ j : Fin b, Fits C (kids j) m H) :
      Fits C (.fork u v L b failed kids) L (H+1)

/-- All actual leaf/internal linear costs sum to one complete width
per level, with one debit per failed node. -/
theorem ClockTree.elapsed_le_invoice {C L H : Nat} {t : ClockTree}
    (h : ClockTree.Fits C t L H) : t.elapsed ≤ C * ((H+1) * L + t.debit) := by
  induction h with
  | leaf u v hu =>
      simpa [ClockTree.elapsed, ClockTree.debit] using hu
  | fork u v L b m H failed kids hWidth hLocal _ ih =>
      let d (j : Nat) : Nat := if hj : j < b then (kids ⟨j,hj⟩).debit else 0
      let e (j : Nat) : Nat := if hj : j < b then (kids ⟨j,hj⟩).elapsed else 0
      let A := C * ((H+1) * m)
      let F := if failed then b * L else 0
      have point (j : Nat) (hj : j < b) : e j ≤ A + C * d j := by
        simp only [e, d, A, dite_eq_left hj]
        simpa only [Nat.mul_add] using ih ⟨j,hj⟩
      have sumMul (g : Nat → Nat) (n : Nat) :
          clockSum (fun j => C * g j) n = C * clockSum g n := by
        induction n with
        | zero => simp [clockSum]
        | succ n h => simp only [clockSum, h, Nat.mul_add]
      have children : clockSum e b ≤ b * A + C * clockSum d b := by
        calc
          _ ≤ clockSum (fun j => A + C * d j) b := clockSum_mono _ _ _ point
          _ = _ := by rw [clockSum_const_add, sumMul]
      have regroup : b * A = C * ((H+1) * L) := by
        dsimp [A]
        rw [hWidth]
        ac_rfl
      have cost : v - u ≤ clockSum e b + C * (L + F) := hLocal
      change v - u ≤ C * (((H+1)+1) * L + (F + clockSum d b))
      rw [regroup] at children
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add] at children cost ⊢
      omega

end TwoTapes.Schedule
