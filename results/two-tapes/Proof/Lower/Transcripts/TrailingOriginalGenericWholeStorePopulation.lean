module

public import TrailingOriginalStandardFairGenericValidAccuracy
public import TrailingOriginalSerialJointOutcomeStandardCensus
public import TrailingOriginalSerialJointTranscriptAmbientRows
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.AdaptiveCube FairPrefixMasks

/-- One actual completed whole store transcript, checking every
scheduled reply (not multiplying or assuming independent marginals). -/
noncomputable def originalTrailingWholeStoreAccept {p κ : Nat} {Q Sym : Type}
    (source : CommandSchedule (StoreTuple κ)) (T : Nat) :
    Option (TrailingState p Q Sym (StoreTuple κ) ×
      List (TrailingReport p (StoreTuple κ) (Fin κ → Bool))) → Bool := by
  classical
  exact fun out => match out with
    | none => false
    | some (_,rows) => decide (∀ (d : Nat) (cmd : StoreTuple κ),
        d < T → source d = some cmd →
        trailingAbsoluteReplyAt rows d = some (fun i =>
          originalVirtualStoreLogicalReply (cmd i)
            (originalTrailingStoreStackAt source i d)))

def originalTrailingWholeStoreAtCap {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (T K : Nat) (x : Nat → Bool) : Prop :=
  originalTrailingWholeStoreAccept source T
    (runTrailingSerialToReply M source x T K 0 (trailingInitial initial)) = true

/-- The same completed whole transcript is retained with a larger
fuel cap on the unchanged original stream. -/
theorem original_trailing_whole_store_cap_mono
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (T K L : Nat) (ordered : K ≤ L) (x : Nat → Bool) :
    originalTrailingWholeStoreAtCap M source initial T K x →
      originalTrailingWholeStoreAtCap M source initial T L x := by
  intro hit
  unfold originalTrailingWholeStoreAtCap at hit ⊢
  cases actual : runTrailingSerialToReply M source x T K 0 (trailingInitial initial) with
  | none =>
      rw [actual] at hit
      change false = true at hit
      cases hit
  | some out =>
      have later := trailing_serial_fixed_cut_absolute_window_completion M source x x
        T K L 0 (trailingInitial initial) out ordered (fun _ _ _ => rfl) actual
      rw [later]
      rwa [actual] at hit

/-- The simultaneous whole-transcript success predicate is exactly
a finite original prefix mask at every actual cap. -/
theorem original_trailing_whole_store_cap_mask
    {p κ : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (T K : Nat) :
    ∃ mask : Mask K, ∀ x, maskEventPred mask x ↔
      originalTrailingWholeStoreAtCap M source initial T K x := by
  obtain ⟨mask,eq,_census⟩ := trailing_original_serial_joint_outcome_finite_mask
    M source T K (trailingInitial initial) (originalTrailingWholeStoreAccept source T)
  exact ⟨mask, fun x => by
    change eval mask x 0 = true ↔
      originalTrailingWholeStoreAccept source T
        (runTrailingSerialToReply M source x T K 0 (trailingInitial initial)) = true
    rw [eq]⟩

/-- Joint chance on every fixed finite valid store word gives one
common finite cap for its finite canonical population. The selected
acceptance follows from the actual whole-run list, no per-reply rate. -/
theorem original_trailing_whole_store_common_ambient_population
    {p κ half H r N n : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple κ) initial).work.header.nextCoin = 0)
    (T unit factor : Nat) (factorPos : 0 < factor)
    (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (covered : N+N ≤ T)
    (sample : Fin n → LabelTreeSample half (Fin κ → Fin r) H)
    (data : Fin n → Fin κ → Fin N → Bool)
    (jointEveryWord : ∀ word : Fin T → StoreTuple κ,
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source T →
      originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
        originalOrdinaryStandardFair {x | ∃ L, originalTrailingWholeStoreAtCap M source initial T L x}) :
    let q := (2 * half) * unit
    ∃ K, let ws := words (T*K)
      ∀ i : Fin n, ws.length ≤ factor * indexEventCount (fun d : Fin ws.length =>
        trailingOriginalSelectedTranscriptAtCap (b := 2 * half) (H := H)
          M (trailingLiteralAmbientCoinTable T ws d) T K q (data i)
          (samplePopTable unit (sample i)) initial) := by
  classical
  intro q
  let source (i : Fin n) := paperBinaryStoreCommands N T (data i)
    (sourceLeafCommand (samplePopTable unit (sample i)) N (4*q))
  have leafPos : 0 < 4*q := Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos)
  have nPos : 0 < N := by
    rw [← queryWidth]
    exact Nat.mul_pos (Nat.pow_pos hb) leafPos
  have extent : (4*q)*(2*half)^H = N := (Nat.mul_comm _ _).trans queryWidth
  have valid (i : Fin n) : OriginalTrailingValidStoreSchedule (source i) T :=
    original_trailing_canonical_schedule_valid T unit (sample i) (data i)
      nPos leafPos extent swing
  let target := originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor)
  let S (i : Fin n) (K : Nat) : Set (Nat → Bool) :=
    {x | originalTrailingWholeStoreAtCap M (source i) initial T K x}
  have incr (i : Fin n) : Monotone (S i) :=
    fun k l ordered x hit => original_trailing_whole_store_cap_mono M (source i) initial T
      k l ordered x hit
  have one (i : Fin n) : ∃ K, target < originalOrdinaryStandardFair (S i K) := by
    obtain ⟨word,eq⟩ := original_trailing_valid_schedule_is_fixed_word (source i) (valid i)
    have guarantee := jointEveryWord word
    rw [eq] at guarantee
    have paid := guarantee (valid i)
    have event : {x | ∃ L, originalTrailingWholeStoreAtCap M (source i) initial T L x} =
        ⋃ L, S i L := by
      ext x
      rw [Set.mem_iUnion]
      rfl
    rw [event, (incr i).measure_iUnion] at paid
    by_contra denied
    have bounded (L : Nat) : originalOrdinaryStandardFair (S i L) ≤ target :=
      le_of_not_gt (fun h => denied ⟨L,h⟩)
    exact (not_lt_of_ge (_root_.iSup_le bounded)) paid
  let caps (i : Fin n) := Classical.choose (one i)
  let K := Finset.univ.sup caps
  have capPaid (i : Fin n) : target < originalOrdinaryStandardFair (S i K) :=
    (Classical.choose_spec (one i)).trans_le (measure_mono (incr i
      (Finset.le_sup (s := Finset.univ) (f := caps) (Finset.mem_univ i))))
  refine ⟨K,?_⟩
  intro ws i
  let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := 2*half) (H := H)
    (Q := Q) (Sym := Sym) q (data i) (samplePopTable unit (sample i))
  let stored (x : Nat → Bool) := runTrailingSerialToReply M (source i) x T K 0 (trailingInitial initial)
  have inclusion : S i K ⊆ {x | accept (stored x) = true} := by
    intro x hit
    change originalTrailingWholeStoreAccept (source i) T (stored x) = true at hit
    cases measured : stored x with
    | none =>
        rw [measured] at hit
        change false = true at hit
        cases hit
    | some outcome =>
        obtain ⟨last,rows⟩ := outcome
        rw [measured] at hit
        change accept (stored x)=true
        rw [measured]
        have all : ∀ (d : Nat) (cmd : StoreTuple κ), d < T → source i d = some cmd →
          trailingAbsoluteReplyAt rows d = some (fun j =>
            originalVirtualStoreLogicalReply (cmd j) (originalTrailingStoreStackAt (source i) j d)) :=
          of_decide_eq_true hit
        have selected : ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
            let m := childWidth (2 * half) H (4 * q) v.1
            let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
            let truth := sourceTrueSelectedTuple q (m / 64)
              (sourceLeafCommand (samplePopTable unit (sample i)) N (4 * q))
              N lo (fun z => List.ofFn (data i z))
            ∀ k : Fin (m / 64), trailingAbsoluteReplyAt rows
              (trailingSelectedAbsoluteOrdinal lo q (m / 64) k) = some (truth k) := by
          intro v j _width _origin _targetTruth k
          obtain ⟨inside,cmd,actual,logical⟩ := original_trailing_canonical_selected_logical_reply
            T unit unitPos hb swing leafDiv queryWidth covered (sample i) (data i) v j k
          have same := all _ cmd inside actual
          rw [logical] at same
          exact same
        unfold accept trailingOriginalSelectedOutcomeBit
        exact @decide_eq_true _ (Classical.propDecidable _) selected
  have funded := (capPaid i).trans_le (measure_mono inclusion)
  have counted := trailing_original_serial_joint_outcome_standard_census
    M (source i) T K factor factorPos (trailingInitial initial) accept funded
  exact trailing_original_joint_serial_census_pays_ambient_rows M T K q factor
    (data i) (samplePopTable unit (sample i)) initial zero reset queryWidth covered counted

end TwoTapes.TrailingInput
