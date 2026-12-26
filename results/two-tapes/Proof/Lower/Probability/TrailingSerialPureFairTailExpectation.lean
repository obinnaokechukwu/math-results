module

public import FairRationalCutMaskMeasurable
public import TrailingSerialCappedChargePrefixTotal

@[expose] public section

namespace TwoTapes.TrailingInput

open FairPrefixMasks FairRationalCut TwoTapes.StagedDecoder

def pureSerialTimeoutEvent {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (j : Nat) : CutStream → Prop :=
  fun x => serialTimeoutFlag M source cut offset s j x = true

theorem pureSerialTimeoutEvent_mask {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (j n : Nat)
    (fits : offset+j ≤ n) :
    pureSerialTimeoutEvent M source cut offset s j =
      maskEventPred (tabulatePrefix n (serialTimeoutFlag M source cut offset s j)) := by
  funext x
  apply propext
  change (serialTimeoutFlag M source cut offset s j x = true) ↔
    eval (tabulatePrefix n (serialTimeoutFlag M source cut offset s j)) x 0 = true
  rw [serialTimeoutFlag_eval M source cut offset j n s x fits]

theorem pureSerialTimeoutEvent_measurable {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (j : Nat) :
    PurePrefixMeasurable (pureSerialTimeoutEvent M source cut offset s j) := by
  rw [pureSerialTimeoutEvent_mask M source cut offset s j (offset+j) (Nat.le_refl _)]
  exact purePrefixMeasurable_mask _

private theorem naturalRatioNonnegative (a n : Nat) : 0 ≤ mkRat (↑a : Int) (2^n) := by
  rw [Rat.mkRat_eq_div, Rat.div_def]
  have pos : (0 : Rat) < ((2^n : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n)
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))
    (Rat.le_of_lt (Rat.inv_pos.mpr pos))

private theorem ratioAddSame (a b d : Nat) (hd : d ≠ 0) :
    mkRat (↑a : Int) d + mkRat (↑b : Int) d = mkRat (↑(a+b) : Int) d := by
  rw [Rat.mkRat_add_mkRat _ _ hd hd, ← Int.add_mul, ← Int.natCast_add]
  exact Rat.mkRat_mul_right hd

private theorem normalizedTimeoutLeaves (f : Nat → CutStream → Bool) (n K : Nat) :
    ratPrefixCost (fun j => ratWeight (tabulatePrefix n (f j))) K =
      mkRat (↑(sumTimeoutLeaves n f K) : Int) (2^n) := by
  induction K with
  | zero => exact (Rat.zero_mkRat _).symm
  | succ K ih =>
    rw [ratPrefixCost_succ, ih, sumTimeoutLeaves]
    exact ratioAddSame _ _ _ (Nat.ne_of_gt (Nat.two_pow_pos n))

private theorem cutPrefixSum_ofRat (f : Nat → Rat) (hf : ∀ i, 0 ≤ f i) (N : Nat) :
    cutPrefixSum (fun i => ofRat (f i) (hf i)) N =
      ofRat (ratPrefixCost f N) (ratPrefixCost_nonnegative f hf N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change add (cutPrefixSum (fun i => ofRat (f i) (hf i)) N) (ofRat (f N) (hf N)) =
      ofRat (ratPrefixCost f (N+1)) (ratPrefixCost_nonnegative f hf (N+1))
    rw [ih, add_ofRat]
    apply FairRationalCut.ext
    intro q
    change q < ratPrefixCost f N + f N ↔ q < ratPrefixCost f (N+1)
    rw [ratPrefixCost_succ]

private theorem cutPrefixSum_congr_lt {f g : Nat → Cut} (N : Nat)
    (h : ∀ j, j < N → f j = g j) : cutPrefixSum f N = cutPrefixSum g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change add (cutPrefixSum f N) (f N) = add (cutPrefixSum g N) (g N)
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h N (Nat.lt_succ_self N)]

def pureSerialCappedMean {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (K n : Nat) : Cut :=
  let score := sumPrefix n (fun x => match runTrailingSerialToReply M source x cut K offset s with
    | none => K
    | some out => out.2.length)
  ofRat (mkRat (↑score : Int) (2^n)) (by
    rw [Rat.mkRat_eq_div, Rat.div_def]
    have pos : (0 : Rat) < ((2^n : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr (Nat.two_pow_pos n)
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.natCast_nonneg _))
      (Rat.le_of_lt (Rat.inv_pos.mpr pos)))

/-- Exact finite actual mean as the prefix of the actual timeout
tail series, with no assumption of almost-sure completion. -/
theorem pureSerialCappedMean_eq_cutPrefixSum {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) (K n : Nat) (fits : offset+K ≤ n) :
    pureSerialCappedMean M source cut offset s K n =
      cutPrefixSum (fun j => rationalMaskOuterCost (pureSerialTimeoutEvent M source cut offset s j)) K := by
  let f := serialTimeoutFlag M source cut offset s
  let w := fun j => ratWeight (tabulatePrefix n (f j))
  let hw := fun j => ratWeight_nonnegative (tabulatePrefix n (f j))
  have prefixEq : cutPrefixSum
      (fun j => rationalMaskOuterCost (pureSerialTimeoutEvent M source cut offset s j)) K =
      cutPrefixSum (fun j => ofRat (w j) (hw j)) K := by
    apply cutPrefixSum_congr_lt
    intro j hj
    have hj' : offset+j ≤ n := Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) offset) fits
    rw [pureSerialTimeoutEvent_mask M source cut offset s j n hj', rationalMaskOuterCost_mask]
    rfl
  rw [prefixEq, cutPrefixSum_ofRat]
  apply FairRationalCut.ext
  intro q
  let charge : CutStream → Nat := fun x =>
    match runTrailingSerialToReply M source x cut K offset s with
    | none => K
    | some out => out.2.length
  change (q < mkRat (Int.ofNat (sumPrefix n charge)) (2^n)) ↔ q < ratPrefixCost w K
  have hsum : sumPrefix n charge = sumTimeoutLeaves n f K :=
    (serialCappedCharge_prefix_total M source cut offset K n s).1
  have hPrice : mkRat (Int.ofNat (sumPrefix n charge)) (2^n) = ratPrefixCost w K :=
    (congrArg (fun a : Nat => mkRat (Int.ofNat a) (2^n)) hsum).trans
      (normalizedTimeoutLeaves f n K).symm
  exact (congrArg (fun a : Rat => q < a) hPrice).to_iff

/-- The genuine original tail expectation is the supremum of the
normalized actual capped means. This is an extended nonnegative value,
not a claim that noncompletion has zero probability. -/
theorem pureSerialTailExpectation_eq_iSup {p : Nat} {Q Cmd Sym Reply : Type}
    (M : TrailingMachine p Q Cmd Sym Reply) (source : CommandSchedule Cmd)
    (cut offset : Nat) (s : TrailingState p Q Sym Cmd) :
    cutSeries (fun j => rationalMaskOuterCost (pureSerialTimeoutEvent M source cut offset s j)) =
      iSup (fun K => pureSerialCappedMean M source cut offset s K (offset+K)) := by
  unfold cutSeries
  apply congrArg iSup
  funext K
  exact (pureSerialCappedMean_eq_cutPrefixSum M source cut offset s K (offset+K) (Nat.le_refl _)).symm

end TwoTapes.TrailingInput
