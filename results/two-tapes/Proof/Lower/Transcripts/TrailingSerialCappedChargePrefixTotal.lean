module

public import TrailingSerialTailCharge
public import FairPrefixMaskTabulate

@[expose] public section

namespace FairPrefixMasks

def sumPrefix : (n : Nat) → ((Nat → Bool) → Nat) → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => sumPrefix n (fun x => f (prependBit false x)) +
      sumPrefix n (fun x => f (prependBit true x))

theorem sumPrefix_add (n : Nat) (f g : (Nat → Bool) → Nat) :
    sumPrefix n (fun x => f x + g x) = sumPrefix n f + sumPrefix n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [sumPrefix, ih]; omega

theorem sumPrefix_mul (n K : Nat) (f : (Nat → Bool) → Nat) :
    sumPrefix n (fun x => K * f x) = K * sumPrefix n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumPrefix, ih, Nat.mul_add]

theorem sumPrefix_le (n : Nat) (f g : (Nat → Bool) → Nat)
    (h : ∀ x, f x ≤ g x) : sumPrefix n f ≤ sumPrefix n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
      have left := ih (fun x => f (prependBit false x))
        (fun x => g (prependBit false x)) (fun x => h (prependBit false x))
      have right := ih (fun x => f (prependBit true x))
        (fun x => g (prependBit true x)) (fun x => h (prependBit true x))
      exact Nat.add_le_add left right

theorem sumPrefix_zero (n : Nat) :
    sumPrefix n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumPrefix, ih, Nat.zero_add]

theorem sumPrefix_indicator (n : Nat) (f : (Nat → Bool) → Bool) :
    sumPrefix n (fun x => if f x then 1 else 0) = count (tabulatePrefix n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumPrefix, tabulatePrefix, count, ih]

/-- Chronological timeout prefix totals at a single fixed sampling depth. -/
def sumTimeoutLeaves (n : Nat) (timedOut : Nat → (Nat → Bool) → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => sumTimeoutLeaves n timedOut j + count (tabulatePrefix n (timedOut j))

end FairPrefixMasks

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder FairPrefixMasks

/-- A single actual timeout flag on the unchanged Appendix B serial runner. -/
def serialTimeoutFlag {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd)
    (j : Nat) (x : Nat → Bool) : Bool :=
  (runTrailingSerialToReply M source x cut j offset s).isNone

/-- The finite flag mask represents a true event on infinite streams,
not the result of artificially completing their suffix with zero bits. -/
theorem serialTimeoutFlag_eval {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset j n : Nat) (s : TrailingState p Q Sym Cmd) (x : Nat → Bool)
    (fits : offset+j ≤ n) :
    eval (tabulatePrefix n (serialTimeoutFlag M source cut offset s j)) x 0 =
      serialTimeoutFlag M source cut offset s j x := by
  apply eval_tabulatePrefix_of_locality
  intro a b same
  unfold serialTimeoutFlag
  have agree : ∀ i, offset ≤ i → i < offset+j → a i = b i :=
    fun i _ hi => same i (Nat.lt_of_lt_of_le hi fits)
  cases ha : runTrailingSerialToReply M source a cut j offset s with
  | some v =>
      rw [trailing_serial_fixed_cut_absolute_window_completion M source a b
        cut j j offset s v (Nat.le_refl _) agree ha]
  | none =>
      cases hb : runTrailingSerialToReply M source b cut j offset s with
      | none => rfl
      | some v =>
          have ha' := trailing_serial_fixed_cut_absolute_window_completion M source b a
            cut j j offset s v (Nat.le_refl _) (fun i lo hi => (agree i lo hi).symm) hb
          rw [ha] at ha'
          contradiction

/-- Exact finite aggregate over equal-depth literal chronological prefixes,
plus a finite Markov inequality for actual timeouts at the cutoff. -/
theorem serialCappedCharge_prefix_total {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset K n : Nat) (s : TrailingState p Q Sym Cmd) :
    let capped := fun x => match runTrailingSerialToReply M source x cut K offset s with
      | none => K
      | some out => out.2.length
    sumPrefix n capped = sumTimeoutLeaves n (serialTimeoutFlag M source cut offset s) K ∧
      K * count (tabulatePrefix n (serialTimeoutFlag M source cut offset s K)) ≤
        sumPrefix n capped := by
  let capped : (Nat → Bool) → Nat := fun x =>
    match runTrailingSerialToReply M source x cut K offset s with
    | none => K
    | some out => out.2.length
  change sumPrefix n capped = sumTimeoutLeaves n (serialTimeoutFlag M source cut offset s) K ∧
    K * count (tabulatePrefix n (serialTimeoutFlag M source cut offset s K)) ≤ sumPrefix n capped
  constructor
  · have atK : ∀ j, sumPrefix n (fun x => trailingSerialTimeoutCount M source x cut offset s j) =
        sumTimeoutLeaves n (serialTimeoutFlag M source cut offset s) j := by
      intro j
      induction j with
      | zero => exact sumPrefix_zero n
      | succ j ih =>
          unfold sumTimeoutLeaves
          change sumPrefix n (fun x => trailingSerialTimeoutCount M source x cut offset s j +
              (if serialTimeoutFlag M source cut offset s j x then 1 else 0)) =
            sumTimeoutLeaves n (serialTimeoutFlag M source cut offset s) j +
              count (tabulatePrefix n (serialTimeoutFlag M source cut offset s j))
          rw [sumPrefix_add, ih, sumPrefix_indicator]
    have same : capped = fun x => trailingSerialTimeoutCount M source x cut offset s K := by
      funext x
      exact (trailing_serial_timeout_count_eq_charge M source x cut K offset s).symm
    exact (congrArg (sumPrefix n) same).trans (atK K)
  · rw [← sumPrefix_indicator, ← sumPrefix_mul]
    apply sumPrefix_le
    intro x
    unfold serialTimeoutFlag capped
    cases runTrailingSerialToReply M source x cut K offset s <;> simp

end TwoTapes.TrailingInput
