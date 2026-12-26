module

public import TrailingOriginalPaperPhysicalOrdinaryChronology
public import TrailingOriginalPaperLogParameters
public import TrailingOriginalPaperFairRateArithmetic
public import FairRationalCutMaskCoverExact
public import FairRationalCutOuterSubadditivity
import TrailingOriginalPaperPhysicalOrdinaryHalfLogLower

@[expose] public section

/-! The existing original hard-word theorem, projected to the actual
ordinary supported command schedule. Only the proof knows the shape
of the canonical population and its authenticated lower history. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder
open FairPrefixMasks FairRationalCut
open TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic

private theorem paper_external_selected_ordinal_in_time
    {b H : Nat} (q N T : Nat) (v : Parent b H) (j : Fin b)
    (k : Fin (childWidth b H (4*q) v.1 / 64))
    (widthAll : b ^ H * (4*q) = N) (timeAll : N+N ≤ T) :
    trailingSelectedAbsoluteOrdinal
      (parentStart b H (4*q) N v + j.val * childWidth b H (4*q) v.1)
      q (childWidth b H (4*q) v.1 / 64) k < T := by
  let width := childWidth b H (4*q) v.1
  let lo := parentStart b H (4*q) 0 v
  have parentEnd : lo + b * width ≤ N := by
    change (0 + v.2.val * (b * width)) + b * width ≤ N
    rw [Nat.zero_add, ← Nat.succ_mul]
    calc
      _ ≤ b ^ v.1.val * (b*width) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt v.2.isLt)
      _ = b ^ H * (4*q) := exact_level_query_width b H (4*q) v.1
      _ = N := widthAll
  have childEnd : lo + j.val*width + width ≤ N := calc
    _ = lo + (j.val+1)*width := by rw [Nat.succ_mul, Nat.add_assoc]
    _ ≤ lo + b*width :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)) _
    _ ≤ _ := parentEnd
  have stageIn : selectedStage q (width/64) k < width := by
    have a := selectedStage_in_window q (width/64) k
    have b64 := Nat.div_mul_le_self width 64
    omega
  have aligned : parentStart b H (4*q) N v = N + lo := by
    simp only [lo, parentStart, Nat.zero_add]
  unfold trailingSelectedAbsoluteOrdinal
  rw [aligned]
  change N + lo + j.val*width + selectedStage q (width/64) k < T
  omega

private theorem paper_external_canonical_supplied
    {κ arity : Nat} (N T : Nat) (words : Fin κ → Fin N → Bool)
    (query : Nat → QueryTuple κ) (i : Nat) (inside : i < T) :
    (originalPaperPadToArity (arity := arity) (paperBinaryStoreCommands N T words query) i).isSome = true := by
  let source := paperBinaryStoreCommands N T words query
  have given : (source i).isSome = true := by
    by_cases load : i < N
    · simp only [source, paperBinaryStoreCommands, ite_eq_left inside,
        dite_eq_left load, Option.isSome_some]
    · by_cases queryAt : i < N+N
      · simp only [source, paperBinaryStoreCommands, ite_eq_left inside,
          dite_eq_right load, ite_eq_left queryAt, Option.isSome_some]
      · simp only [source, paperBinaryStoreCommands, ite_eq_left inside,
          dite_eq_right load, ite_eq_right queryAt, Option.isSome_some]
  change (originalPaperPadToArity (arity := arity) source i).isSome = true
  cases issued : source i with
  | none =>
      rw [issued] at given
      cases given
  | some value =>
      simp only [originalPaperPadToArity, issued, Option.map_some, Option.isSome_some]

/-- The exact canonical proof supplies one T-action schedule whose
literal original physical work cut is paid for all rational tests.
All its original selected reports are covered by the supplied-prefix
hypothesis; there is no positivity promise about an out-of-range
ordinal or any assertion about a second run. -/
theorem trailing_original_paper_physical_ordinary_supported_schedule_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (virtualBlank : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (large :
      let A := (32 * (2 * p + 4)) *
        originalStoreCappedLedgerCoefficient p β (originalPaperConfidenceExponent advDen)
      2 ^ (2 ^ max 4 (2 * A)) ≤ T)
    (pTwo : 2 ≤ p) (initialState : Q) (physicalBlank : Sym)
    (controlCode : OriginalPaperOrdinaryHeldControl arity Q Γ → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (OriginalPaperOrdinaryHeldControl arity Q Γ))
    (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (correct :
      ∀ (source : CommandSchedule (StoreTuple arity)),
        (∀ i, i < T → (source i).isSome = true) →
        ∀ (d : Nat), d < T → ∀ (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
          (rationalMaskOuterCost (fun bits => ∃ L,
            OriginalPaperOrdinaryRawReferenceEvent M encode virtualBlank source
              (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) d L bits)).lower s) :
    let g := originalPaperConfidenceExponent advDen
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32 * (2 * p + 4)) * C
    0 < T ∧ ∃ source : CommandSchedule (StoreTuple arity),
      (∀ i, i < T → (source i).isSome = true) ∧
      ∀ t : Rat, t < mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2)) →
        (cutSeries (fun k => rationalMaskOuterCost (fun bits =>
          ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode virtualBlank source bits
            (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) T 0 k))).lower t := by
  intro g C A
  have g3 : 3 ≤ g := Nat.le_add_left 3 advDen
  obtain ⟨_unitPos, _hb, _, _, _, _, _, _, _, _, _, _, totalWidth, timeFits, _⟩ :=
    trailing_original_paper_log_parameters p β ((c+2)+2*(p+1)) g T enough g3
  have timeExplicit : 2 ^ horizonS T + 2 ^ horizonS T ≤ T := timeFits
  have Tpos : 0 < T := Nat.lt_of_lt_of_le (Nat.two_pow_pos (horizonS T))
    (Nat.le_trans (Nat.le_add_right _ _) timeExplicit)
  have lower := trailing_original_paper_physical_ordinary_half_log_lower more M encode distinct
    virtualBlank T advNum advDen numPos denPos enough large pTwo initialState physicalBlank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse (by
      intro _S _D H N _b half unit q _radius _Population x words global query source v j m lo i s below
      let padded := originalPaperPadToArity (arity := arity) source
      have allInput : ∀ a, a < T → (padded a).isSome = true :=
        paper_external_canonical_supplied N T words query
      let d := trailingSelectedAbsoluteOrdinal lo q (m / 64) i
      have inside : d < T :=
        paper_external_selected_ordinal_in_time q N T v j i totalWidth timeFits
      exact correct padded allInput d inside s below)
  obtain ⟨x, lowerOnX⟩ := lower
  let S := horizonS T
  let D := 2 ^ ceilBinaryLog S
  let H := lowerDepth S p
  let N := 2 ^ S
  let b := branching p D
  let half := b / 2
  let unit := (2 ^ lowerLeafExponent S p) / (4*b)
  let q := (2*half)*unit
  let radius := labelRadius p D
  let words := originalIndexedData (p+1) half radius H N x
  let global := samplePopTable unit (originalIndexedLabels (p+1) half radius H N x)
  let query := sourceLeafCommand global N (4*q)
  let source := paperBinaryStoreCommands N T words query
  let padded := originalPaperPadToArity (arity := arity) source
  have supplied : ∀ i, i < T → (padded i).isSome = true :=
    paper_external_canonical_supplied N T words query
  exact ⟨Tpos,padded,supplied,lowerOnX⟩

end TwoTapes.TrailingInput
