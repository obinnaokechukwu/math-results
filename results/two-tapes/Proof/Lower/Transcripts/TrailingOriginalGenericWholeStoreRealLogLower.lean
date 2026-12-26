module

public import TrailingOriginalGenericWholeStorePopulation
public import TrailingOriginalCanonicalCappedDebitFromJointTranscript
public import TrailingCanonicalFairDebitSelection
public import TrailingOriginalGenericValidWordRealLogLower

@[expose] public section

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic FairPrefixMasks FairRationalCut TwoTapes.AdaptiveCube

/-- The true broader trailing whole-transcript guarantee is separate
from pointwise accuracy. The 1/factor strict success slack pays the
original joint debit and one fixed valid complete word. -/
theorem original_trailing_whole_store_real_log_lower
    {p β c : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (T g : Nat) (hg : 3 ≤ g)
    (enough : originalTrailingTwoModeTCutoff p β c g ≤ T) (time : 4 ≤ T)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : (trailingInitial (Cmd := StoreTuple (p+1)) initial).work.header.nextCoin = 0)
    (pTwo : 2 ≤ p)
    (blank : Sym) (controlCode : Q → BitVec c) (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option Q) (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (joint : ∀ word : Fin T → StoreTuple (p+1),
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source T →
      originalOrdinaryFairRationalValue (mkRat (1 : Nat) (2*(2^g-1))) <
        originalOrdinaryStandardFair {x | ∃ L, originalTrailingWholeStoreAtCap M source initial T L x}) :
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32*(2*p+4))*C
    0 < A ∧ ∃ word : Fin (T+1) → StoreTuple (p+1),
      let source := originalTrailingStoreScheduleOfWord word
      OriginalTrailingValidStoreSchedule source (T+1) ∧
      let work := originalTrailingExtendedSerialWork M source (T+1) 0 (trailingInitial initial)
      Measurable work ∧
      ENNReal.ofReal (originalPaperRealRoundRate (((T+1 : Nat) : ℝ))/(8*(A : ℝ))) ≤
        MeasureTheory.lintegral originalOrdinaryStandardFair work := by
  intro C A
  let S := horizonS T
  let DE := ceilBinaryLog S
  let D := 2^DE
  let H := lowerDepth S p
  let le := lowerLeafExponent S p
  let N := 2^S
  let b := branching p D
  let half := b/2
  let a := b/4
  let unit := (2^le)/(4*b)
  let q := (2*half)*unit
  let r := labelRadius p D
  let factor := 2*(2^g-1)
  let F := (32*(2*p+4)) * (T.log2).log2
  let W := H*(N/2)
  let Population := OriginalDataLabelPopulation (p+1) half r H N
  let data (x : Fin (Fintype.card Population)) := originalIndexedData (p+1) half r H N x
  let sample (x : Fin (Fintype.card Population)) := originalIndexedLabels (p+1) half r H N x
  let source (x : Fin (Fintype.card Population)) :=
    paperBinaryStoreCommands N T (data x) (sourceLeafCommand (samplePopTable unit (sample x)) N (4*q))
  let start := trailingInitial (Cmd := StoreTuple (p+1)) initial
  have pPos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0<2) pTwo
  have factorPos : 0 < factor := by
    have powBound : (2 : Nat)^1 ≤ 2^g := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hg)
    exact Nat.mul_pos (by decide) (by omega)
  obtain ⟨unitPos,hb,group,canonical,swing,large,extent,dyadicRoof,arityRoof,fits,leafSize,
    leafDiv,queryWidth,covered,hH,granular,leafHalf,halfEnough,etaScale,etaCut,listCut,Fpos,Cpos,logPaid⟩ :=
    trailing_original_paper_log_parameters p β c g T enough hg
  obtain ⟨K,rows⟩ := original_trailing_whole_store_common_ambient_population
    M initial zero reset T unit factor factorPos unitPos hb swing leafDiv queryWidth covered sample data joint
  let ws := words (T*K)
  have debit := trailing_original_canonical_capped_debit_from_joint_transcript
    (half := half) (a := a) (H := H) (β := β) (c := c) (DE := DE) (le := le) (S := S)
    M (canonicalFairLiteralCoinTable T ws) T K unit g initial zero pPos unitPos hb group canonical
    swing large extent dyadicRoof arityRoof fits leafSize leafDiv queryWidth covered hg hH granular
    leafHalf halfEnough etaScale etaCut listCut blank controlCode symbolCode readControl readSymbol
    controlInverse symbolInverse rows
  obtain ⟨x,paid⟩ := trailing_canonical_select_expected_row_of_finite_debit M source
    T K W C start reset Cpos debit
  have leafPos : 0 < 4*q := Nat.mul_pos (by decide) (Nat.mul_pos hb unitPos)
  have valid : OriginalTrailingValidStoreSchedule (source x) T :=
    original_trailing_canonical_schedule_valid T unit (sample x) (data x)
      (Nat.two_pow_pos S) leafPos ((Nat.mul_comm _ _).trans queryWidth) swing
  have Apos : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) Cpos
  let ext := originalTrailingExtendStoreSchedule (source x) T
  have extValid : OriginalTrailingValidStoreSchedule ext (T+1) :=
    original_trailing_extended_schedule_valid (source x) T valid
  obtain ⟨word,wordEq⟩ := original_trailing_valid_schedule_is_fixed_word ext extValid
  have startLe : start.work.header.ordinal ≤ T := by
    change initial.header.ordinal ≤ T
    rw [zero]
    exact Nat.zero_le _
  have workLe : MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M (source x) T 0 start) ≤
      MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M ext (T+1) 0 start) :=
    MeasureTheory.lintegral_mono (original_trailing_extended_schedule_work_le M (source x) T start startLe)
  have denom : F*C = A*(T.log2).log2 := by unfold F A; ac_rfl
  have dpos : 0 < A*(T.log2).log2 := by
    rw [← denom]
    exact Nat.mul_pos Fpos Cpos
  have ratio : mkRat (T*(T.log2+1) : Nat) (F*C) ≤ mkRat W C := by
    apply original_paper_mkRat_le_of_cross _ _ _ _ (Nat.mul_pos Fpos Cpos) Cpos
    calc
      _ ≤ (F*W)*C := Nat.mul_le_mul_right C logPaid
      _ = (F*C)*W := by ac_rfl
  have halfRatio : mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) ≤ mkRat W C := by
    apply le_trans _ ratio
    rw [denom]
    apply original_paper_mkRat_le_of_cross _ _ _ _ (Nat.mul_pos (by decide) dpos) dpos
    have double : A*T.log2.log2 ≤ 2*(A*T.log2.log2) := by
      rw [Nat.two_mul]
      exact Nat.le_add_left _ _
    calc
      T*(T.log2+1)*(A*T.log2.log2) ≤ T*(T.log2+1)*(2*(A*T.log2.log2)) :=
        Nat.mul_le_mul_left (T*(T.log2+1)) double
      _ = 2*(A*T.log2.log2)*(T*(T.log2+1)) := Nat.mul_comm _ _
  have halfPaid : ENNReal.ofReal
      ((mkRat (T*(T.log2+1) : Nat) (2*(A*T.log2.log2)) : Rat) : ℝ) ≤
      MeasureTheory.lintegral originalOrdinaryStandardFair
        (originalTrailingExtendedSerialWork M ext (T+1) 0 start) := by
    apply original_trailing_standard_threshold_le
    intro t nonneg below
    have strict : t < mkRat W C := lt_of_lt_of_le below halfRatio
    have cutPaid := paid t strict
    exact (original_trailing_standard_serial_work_tail_lower M (source x) T 0 start t nonneg cutPaid).trans_le workLe
  refine ⟨Apos,word,?_⟩
  rw [wordEq]
  exact ⟨extValid, original_trailing_extended_serial_work_measurable M ext (T+1) 0 start,
    original_paper_real_log_lower_of_rational_expected T A time Apos _ halfPaid⟩

end TwoTapes.TrailingInput
