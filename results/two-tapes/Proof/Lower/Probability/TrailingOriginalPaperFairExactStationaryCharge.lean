module

public import FairRationalCutFiniteCaratheodory

@[expose] public section

/-! The exact fair lower-cut arithmetic after the stationary intake
event has been identified on an actual paired execution. This is not
a substitute for that event identification. -/

namespace TwoTapes.TrailingInput

open FairPrefixMasks FairRationalCut

private theorem original_paper_cut_prefix_mono_add (f : Nat → Cut) (n extra : Nat) :
    cutPrefixSum f n ≤ cutPrefixSum f (n + extra) := by
  induction extra with
  | zero => exact fun _ h => h
  | succ k ih =>
      have step : add (cutPrefixSum f (n+k)) zero ≤
          add (cutPrefixSum f (n+k)) (f (n+k)) :=
        add_mono (fun _ h => h) (zero_le (f (n+k)))
      rw [add_zero_right] at step
      exact fun q h => step q (ih q h)

private theorem original_paper_cut_series_paid_shift (m : Nat) (f g : Nat → Cut)
    (first : ∀ i, i < m → f i = ofRat 1 (by decide))
    (later : ∀ i, f (m+i) = g i) :
    cutSeries f = add (ofRat (m : Rat) Rat.natCast_nonneg) (cutSeries g) := by
  have firstPrefix : ∀ k, k ≤ m →
      cutPrefixSum f k = ofRat (k : Rat) Rat.natCast_nonneg := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have before : k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
        change add (cutPrefixSum f k) (f k) =
          ofRat ((k+1 : Nat) : Rat) Rat.natCast_nonneg
        rw [ih (Nat.le_of_lt before), first k before, add_ofRat]
        apply FairRationalCut.ext
        intro q
        change (q < (k : Rat) + 1 ↔ q < ((k+1 : Nat) : Rat))
        have one : ((1 : Nat) : Rat) = (1 : Rat) := Rat.natCast_ofNat
        rw [Rat.natCast_add, one]
  have shifted (k : Nat) : cutPrefixSum f (m+k) =
      add (ofRat (m : Rat) Rat.natCast_nonneg) (cutPrefixSum g k) := by
    induction k with
    | zero =>
        rw [Nat.add_zero, firstPrefix m (Nat.le_refl m)]
        exact (add_zero_right _).symm
    | succ k ih =>
        change add (cutPrefixSum f (m+k)) (f (m+k)) =
          add (ofRat (m : Rat) Rat.natCast_nonneg) (add (cutPrefixSum g k) (g k))
        rw [ih, later k, add_assoc]
  have cofinal : cutSeries f = iSup (fun k => cutPrefixSum f (m+k)) := by
    unfold cutSeries
    apply FairRationalCut.ext
    intro q
    constructor
    · have infers (n : Nat) :
          cutPrefixSum f n ≤ iSup (fun k => cutPrefixSum f (m+k)) := by
        by_cases atLeast : m ≤ n
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le atLeast
          exact le_iSup (fun k => cutPrefixSum f (m+k)) k
        · have before : n ≤ m := Nat.le_of_lt (Nat.lt_of_not_ge atLeast)
          obtain ⟨d, equal⟩ := Nat.exists_eq_add_of_le before
          have prefixLE : cutPrefixSum f n ≤ cutPrefixSum f m := by
            rw [equal]
            exact original_paper_cut_prefix_mono_add f n d
          exact fun r h => le_iSup (fun k => cutPrefixSum f (m+k)) 0 r (prefixLE r h)
      exact iSup_le (cutPrefixSum f) (iSup (fun k => cutPrefixSum f (m+k))) infers q
    · exact iSup_le (fun k => cutPrefixSum f (m+k)) (iSup (cutPrefixSum f))
        (fun k => le_iSup (cutPrefixSum f) (m+k)) q
  calc
    cutSeries f = iSup (fun k => cutPrefixSum f (m+k)) := cofinal
    _ = iSup (fun k => add (ofRat (m : Rat) Rat.natCast_nonneg) (cutPrefixSum g k)) :=
      congrArg iSup (funext shifted)
    _ = iSup (fun k => add (cutPrefixSum g k) (ofRat (m : Rat) Rat.natCast_nonneg)) :=
      congrArg iSup (funext fun k => add_comm _ _)
    _ = add (cutSeries g) (ofRat (m : Rat) Rat.natCast_nonneg) :=
      (add_iSup_left 0 (cutPrefixSum g) _).symm
    _ = add (ofRat (m : Rat) Rat.natCast_nonneg) (cutSeries g) := add_comm _ _

/-- After literal event identification, erase the exact m stationary
intake ticks from the fair timeout-tail cut. Whole-stream initial
timeout rows are one each, including trajectories that never return. -/
theorem original_paper_fair_exact_stationary_charge
    (m : Nat) (billed work : Nat → CutStream → Prop)
    (before : ∀ j, j < m → ∀ x, billed j x)
    (after : ∀ j x, billed (m+j) x ↔ work j x) :
    cutSeries (fun j => rationalMaskOuterCost (billed j)) =
      add (ofRat (m : Rat) Rat.natCast_nonneg)
        (cutSeries (fun j => rationalMaskOuterCost (work j))) := by
  apply original_paper_cut_series_paid_shift m
  · intro j h
    have same : rationalMaskOuterCost (billed j) =
        rationalMaskOuterCost (fun _ => True) :=
      rationalMaskOuterCost_congr (fun x => ⟨fun _ => True.intro, fun _ => before j h x⟩)
    exact same.trans rationalMaskOuterCost_total
  · intro j
    exact rationalMaskOuterCost_congr (after j)

end TwoTapes.TrailingInput
