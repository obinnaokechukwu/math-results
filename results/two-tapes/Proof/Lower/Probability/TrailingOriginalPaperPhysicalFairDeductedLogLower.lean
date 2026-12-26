module

public import TrailingOriginalPaperFairStrongLogLower
public import TrailingOriginalPaperPhysicalPortDesignatedReply
public import TrailingOriginalPaperPhysicalPortControlCodec
public import TrailingOriginalPaperPhysicalPortFairWorkCost

@[expose] public section

/-! Paper-scale lower cut for actual normalized external physical work,
after the exact stationary intakes have been removed. Correctness is
still the explicit same-input raw converted observation promise; this
does not silently assume the full manuscript virtual transcript. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

def originalPaperPhysicalRawObservedCorrectEvent
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (initial : ReplayState p Q Sym)
    (d K : Nat) (truth : Fin κ → Bool) (stream : CutStream) : Prop :=
  ((trailingSerialLiteralAbsoluteReplyAtCap (originalPaperPreDriver program)
    (originalPaperCompiledPreSource encode dummy source) stream (d+1) K
    (originalPaperPhysicalRawStart initial)).bind
      (fun reply => (source d).map (fun cmd => originalVirtualStoreReportReply encode cmd reply))) =
      some truth

private theorem paper_port_canonical_correct_cut
    {p κ : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p κ Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (source : CommandSchedule (StoreTuple κ)) (start : ReplayState p Q Sym)
    (zero : start.header.ordinal = 0) (d : Nat) (truth : Fin κ → Bool) :
    rationalMaskOuterCost (fun bits => ∃ L,
      originalPaperPhysicalRawObservedCorrectEvent program encode dummy source start d L truth bits) =
    rationalMaskOuterCost (fun bits => ∃ L,
      pureSerialObservedCorrectEvent (originalPaperStorePreAdapter program encode dummy)
        ⟨source, d, originalPaperPhysicalStoreStart start, truth⟩ L bits) := by
  apply rationalMaskOuterCost_congr
  intro stream
  constructor
  · rintro ⟨L, rawHit⟩
    have same := original_paper_physical_port_designated_reply program encode dummy source stream
      start zero d L
    exact ⟨L, same.symm.trans rawHit⟩
  · rintro ⟨L, storeHit⟩
    have same := original_paper_physical_port_designated_reply program encode dummy source stream
      start zero d L
    exact ⟨L, same.trans storeHit⟩

private theorem paper_port_lower_after_paid_nat (work : Cut) (m : Nat) (t : Rat)
    (hit : (add (ofRat (m : Rat) Rat.natCast_nonneg) work).lower (t + (m : Rat))) :
    work.lower t := by
  obtain ⟨x, y, paid, workY, bigger⟩ :=
    (add_lower_iff (ofRat (m : Rat) Rat.natCast_nonneg) work (t + (m : Rat))).mp hit
  have xBelow : x < (m : Rat) := paid
  have yAbove : t < y := Rat.not_le.mp (by
    intro yBelow
    have xy : x + y ≤ (m : Rat) + y :=
      Rat.add_le_add_right.mpr (Rat.le_of_lt xBelow)
    have yt : (m : Rat) + y ≤ t + (m : Rat) := by
      rw [Rat.add_comm t (m : Rat)]
      exact Rat.add_le_add_left.mpr yBelow
    exact (Rat.not_le.mpr bigger) (Rat.le_trans xy yt))
  exact work.down (Rat.le_of_lt yAbove) workY

/-- On the identical fixed original input, shift the strong lower cut
by exactly the paid stationary intakes to the genuine original raw
physical work count, not a second expectation hypothesis. -/
theorem trailing_original_paper_physical_fair_deducted_log_lower
    {p β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p (p+1) Q Sym Γ) (encode : Bool → Γ) (dummy : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : initial.header.nextCoin = 0)
    (pTwo : 2 ≤ p)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correct :
      let S := horizonS T
      let D := 2 ^ ceilBinaryLog S
      let H := lowerDepth S p
      let N := 2 ^ S
      let b := branching p D
      let half := b / 2
      let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
      let q := (2 * half) * unit
      let radius := labelRadius p D
      let Population := OriginalDataLabelPopulation (p + 1) half radius H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half radius H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
        let query := sourceLeafCommand global N (4 * q)
        let source := paperBinaryStoreCommands N T words query
        ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
          let m := childWidth (2 * half) H (4 * q) v.1
          let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
          ∀ (i : Fin (m / 64)) (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
            (rationalMaskOuterCost (fun bits => ∃ L, originalPaperPhysicalRawObservedCorrectEvent
              program encode dummy source initial (trailingSelectedAbsoluteOrdinal lo q (m / 64) i)
              L (truth i) bits)).lower s) :
    let g := originalPaperConfidenceExponent advDen
    let S := horizonS T
    let D := 2 ^ ceilBinaryLog S
    let H := lowerDepth S p
    let N := 2 ^ S
    let b := branching p D
    let half := b / 2
    let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
    let q := (2 * half) * unit
    let radius := labelRadius p D
    let Population := OriginalDataLabelPopulation (p + 1) half radius H N
    let F := (32 * (2 * p + 4)) * (T.log2).log2
    let C := originalStoreCappedLedgerCoefficient p β g
    ∃ x : Fin (Fintype.card Population),
      let words := originalIndexedData (p + 1) half radius H N x
      let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      ∀ t : Rat, t + (T : Rat) < mkRat (T * (T.log2 + 1) : Nat) (F * C) →
        (cutSeries (fun k => rationalMaskOuterCost
          (fun stream => ¬ OriginalPaperPhysicalWorkSuccess
            program encode dummy source stream initial T 0 k))).lower t := by
  intro g S D H N b half unit q radius Population F C
  let M := originalPaperStorePreAdapter program encode dummy
  let lifted : ReplayState p (OriginalPaperStorePortPhase Q (p+1)) Sym :=
    originalPaperPhysicalLift (@OriginalPaperStorePortPhase.boot Q (p+1)) initial
  have liftedZero : lifted.header.ordinal = 0 := zero
  have liftedReset :
      (trailingInitial (Cmd := StoreTuple (p+1)) lifted).work.header.nextCoin = 0 := reset
  have hT := trailing_original_two_mode_horizon_allowances p β ((c+2)+2*(p+1))
    (originalPaperConfidenceExponent advDen) T enough
  have positiveT : 0 < T := Nat.lt_of_lt_of_le (by decide : 0 < 2) hT.1
  have adapterCorrect :
      let S := horizonS T
      let D := 2 ^ ceilBinaryLog S
      let H := lowerDepth S p
      let N := 2 ^ S
      let b := branching p D
      let half := b / 2
      let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
      let q := (2 * half) * unit
      let radius := labelRadius p D
      let Population := OriginalDataLabelPopulation (p + 1) half radius H N
      ∀ x : Fin (Fintype.card Population),
        let words := originalIndexedData (p + 1) half radius H N x
        let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
        let query := sourceLeafCommand global N (4 * q)
        let source := paperBinaryStoreCommands N T words query
        ∀ (v : Parent (2 * half) H) (j : Fin (2 * half)),
          let m := childWidth (2 * half) H (4 * q) v.1
          let lo := parentStart (2 * half) H (4 * q) N v + j.val * m
          let truth := sourceTrueSelectedTuple q (m / 64) query N lo (fun i => List.ofFn (words i))
          ∀ (i : Fin (m / 64)) (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
            (rationalMaskOuterCost (fun bits => ∃ L, pureSerialObservedCorrectEvent M
              ⟨source, trailingSelectedAbsoluteOrdinal lo q (m / 64) i,
                originalPaperPhysicalStoreStart initial, truth i⟩ L bits)).lower s := by
    intro S' D' H' N' b' half' unit' q' radius' Population'
      x words global query source v j m lo truth i t small
    have sourceMass := correct x v j i t small
    have mapped := paper_port_canonical_correct_cut program encode dummy source initial zero
      (trailingSelectedAbsoluteOrdinal lo q' (m/64) i) (truth i)
    change (rationalMaskOuterCost (fun bits => ∃ L,
      originalPaperPhysicalRawObservedCorrectEvent program encode dummy source initial
        (trailingSelectedAbsoluteOrdinal lo q' (m/64) i) L (truth i) bits)).lower t at sourceMass
    rw [mapped] at sourceMass
    exact sourceMass
  have chosen := trailing_original_paper_fair_strong_log_lower_of_positive_advantage M
    T advNum advDen numPos denPos enough lifted liftedZero liftedReset pTwo blank
    (originalPaperPortControlCode controlCode) symbolCode (originalPaperPortReadControlCode readControl)
    readSymbol (original_paper_port_control_codec_inverse controlCode readControl controlInverse)
    symbolInverse adapterCorrect
  obtain ⟨x, lower⟩ := chosen
  refine ⟨x, ?_⟩
  intro words global source t below
  have paid := lower (t + (T : Rat)) below
  change (cutSeries (fun k => rationalMaskOuterCost
    (pureSerialTimeoutEvent M source T 0 (originalPaperPhysicalStoreStart (κ := p+1) initial) k))).lower
    (t + (T : Rat)) at paid
  have subtract := original_paper_physical_port_fair_work_cost program encode dummy source
    initial zero T 0 positiveT
  rw [subtract] at paid
  exact paper_port_lower_after_paid_nat _ T t paid

end TwoTapes.TrailingInput
