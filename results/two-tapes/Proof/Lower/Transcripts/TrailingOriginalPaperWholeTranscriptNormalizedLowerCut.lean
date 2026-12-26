module

public import TrailingOriginalCanonicalCappedDebitFromJointTranscript
public import TrailingCanonicalFairDebitSelection
public import TrailingOriginalPaperLogParameters
public import TrailingOriginalPaperFairRateArithmetic
public import TrailingOriginalPaperPhysicalLinearChargeAbsorption
public import TrailingOriginalPaperPhysicalPortControlCodec
public import TrailingOriginalPaperPhysicalPortFairWorkCost

@[expose] public section

/-! The unchanged original finite debit and stationary intake subtraction
on an actual normalized p+1-tape program. The physical cut names
that same normalized program; no ordinary embedding is assumed here. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut TwoTapes.AdaptiveCube

private theorem original_normalized_whole_lower_after_stationary (work : Cut) (m : Nat) (t : Rat)
    (hit : (add (ofRat (m : Rat) Rat.natCast_nonneg) work).lower (t + (m : Rat))) :
    work.lower t := by
  obtain ⟨x,y,paid,workY,bigger⟩ :=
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

theorem trailing_original_paper_whole_transcript_normalized_lower_cut
    {p β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (program : OriginalPaperPreWorkProgram p (p+1) Q Sym Γ) (encode : Bool → Γ) (blank : Γ)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : initial.header.nextCoin = 0) (T g : Nat) (hg : 3 ≤ g) (pTwo : 2 ≤ p)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1)) g ≤ T)
    (large : let A := (32 * (2 * p + 4)) * originalStoreCappedLedgerCoefficient p β g
      2 ^ (2 ^ max 4 (2*A)) ≤ T)
    (physicalBlank : Sym)
    (controlCode : Q → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (Q))
    (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (joint :
      let S := horizonS T
      let D := 2 ^ ceilBinaryLog S
      let H := lowerDepth S p
      let N := 2 ^ S
      let b := branching p D
      let half := b / 2
      let unit := (2 ^ lowerLeafExponent S p) / (4 * b)
      let q := (2 * half) * unit
      let r := labelRadius p D
      let Population := OriginalDataLabelPopulation (p+1) half r H N
      let factor := 2 * (2 ^ g - 1)
      let store := originalPaperStorePreAdapter program encode blank
      let start := originalPaperPhysicalLift
        (@OriginalPaperStorePortPhase.boot (Q) (p+1))
        initial
      ∃ K, let ws := words (T*K)
        ∀ x : Fin (Fintype.card Population), ws.length ≤ factor * indexEventCount
          (fun d : Fin ws.length =>
            trailingOriginalSelectedTranscriptAtCap (b := 2 * half) (H := H) store
              (canonicalFairLiteralCoinTable T ws d) T K q
              (originalIndexedData (p+1) half r H N x)
              (samplePopTable unit (originalIndexedLabels (p+1) half r H N x)) start)) :
    let A := (32 * (2 * p + 4)) * originalStoreCappedLedgerCoefficient p β g
    ∃ source : CommandSchedule (StoreTuple (p+1)),
      (∀ i, i < T → (source i).isSome = true) ∧
      ∀ t : Rat, t < mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2)) →
        (cutSeries (fun k => rationalMaskOuterCost (fun stream =>
          ¬ OriginalPaperPhysicalWorkSuccess program encode blank source stream initial T 0 k))).lower t := by
  intro A
  let c' := (c+2)+2*(p+1)
  let S := horizonS T
  let DE := ceilBinaryLog S
  let D := 2 ^ DE
  let H := lowerDepth S p
  let le := lowerLeafExponent S p
  let N := 2 ^ S
  let b := branching p D
  let half := b / 2
  let a := b / 4
  let unit := (2 ^ le) / (4 * b)
  let q := (2 * half) * unit
  let r := labelRadius p D
  let F := (32 * (2 * p + 4)) * (T.log2).log2
  let C := originalStoreCappedLedgerCoefficient p β g
  let W := H * (N / 2)
  let Population := OriginalDataLabelPopulation (p+1) half r H N
  let data (x : Fin (Fintype.card Population)) := originalIndexedData (p+1) half r H N x
  let global (x : Fin (Fintype.card Population)) :=
    samplePopTable unit (originalIndexedLabels (p+1) half r H N x)
  let source (x : Fin (Fintype.card Population)) :=
    paperBinaryStoreCommands N T (data x) (sourceLeafCommand (global x) N (4*q))
  let held := initial
  let lifted : ReplayState p
      (OriginalPaperStorePortPhase (Q) (p+1)) Sym :=
    originalPaperPhysicalLift OriginalPaperStorePortPhase.boot held
  let store := originalPaperStorePreAdapter program encode blank
  let ini := trailingInitial (Cmd := StoreTuple (p+1)) lifted
  have zHeld : held.header.ordinal = 0 := zero
  have zLifted : lifted.header.ordinal = 0 := zero
  have rIni : ini.work.header.nextCoin = 0 := reset
  have pPos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) pTwo
  obtain ⟨unitPos,hb,group,canonical,swing,late,extent,dyadicRoof,arityRoof,
      fits,leafSize,leafDiv,queryWidth,covered,hH,granular,leafHalf,halfEnough,
      etaScale,etaCut,listCut,Fpos,Cpos,logPaid⟩ :=
    trailing_original_paper_log_parameters p β c' g T enough hg
  have positiveT : 0 < T :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2 : Nat))) (Nat.le_trans
      (Nat.le_add_right N N) covered)
  obtain ⟨K,rows⟩ := joint
  let ws := words (T*K)
  let tables := canonicalFairLiteralCoinTable T ws
  have debit := trailing_original_canonical_capped_debit_from_joint_transcript
    (half := half) (a := a) (H := H) (β := β) (c := c') (DE := DE) (le := le) (S := S)
    store tables T K unit g lifted zLifted pPos unitPos hb group canonical swing late extent
    dyadicRoof arityRoof fits leafSize leafDiv queryWidth covered hg hH granular leafHalf halfEnough
    etaScale etaCut listCut physicalBlank (originalPaperPortControlCode controlCode)
    symbolCode (originalPaperPortReadControlCode readControl) readSymbol
    (original_paper_port_control_codec_inverse controlCode readControl controlInverse)
    symbolInverse rows
  have paid : ∃ x : Fin (Fintype.card Population),
      W * ws.length ≤ C * sumFin (fun d : Fin ws.length =>
        trailingCappedMeasuredCost store (source x) (canonicalFairLiteralCoinTable T ws d)
          T K ini) := debit
  obtain ⟨x,lower⟩ := trailing_canonical_select_expected_row_of_finite_debit store source
    T K W C ini rIni Cpos paid
  have ratio : mkRat (T * (T.log2+1) : Nat) (F*C) ≤ mkRat W C := by
    apply original_paper_mkRat_le_of_cross _ _ _ _ (Nat.mul_pos Fpos Cpos) Cpos
    calc
      (T * (T.log2+1)) * C ≤ (F*W) * C := Nat.mul_le_mul_right C logPaid
      _ = (F*C) * W := by ac_rfl
  have Apos : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) Cpos
  refine ⟨source x,?_,?_⟩
  · intro i inside
    unfold source paperBinaryStoreCommands
    rw [ite_eq_left inside]
    split
    · rfl
    · split <;> rfl
  · intro t below
    have shifted := original_paper_raw_half_rate_test A T Apos large t below
    have denominator : A * (T.log2).log2 = F*C := by
      change (((32 * (2 * p + 4)) * C) * (T.log2).log2) =
        ((32 * (2 * p + 4)) * (T.log2).log2) * C
      ac_rfl
    rw [denominator] at shifted
    have storePaid := lower (t + (T : Rat)) (Rat.not_le.mp
      (fun denied => (Rat.not_le.mpr shifted) (Rat.le_trans ratio denied)))
    have equality := original_paper_physical_port_fair_work_cost
      program encode blank (source x) held zHeld T 0 positiveT
    change (cutSeries (fun k => rationalMaskOuterCost
      (pureSerialTimeoutEvent store (source x) T 0
        (originalPaperPhysicalStoreStart (κ := p+1) held) k))).lower
          (t + (T : Rat)) at storePaid
    rw [equality] at storePaid
    exact original_normalized_whole_lower_after_stationary _ T t storePaid

end TwoTapes.TrailingInput
