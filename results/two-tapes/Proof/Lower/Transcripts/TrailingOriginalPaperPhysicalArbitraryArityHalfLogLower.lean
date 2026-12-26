module

public import TrailingOriginalPaperPhysicalWideReferenceFairLogLower
public import TrailingOriginalPaperPhysicalLinearChargeAbsorption

@[expose] public section

/-! The conventional finite number of virtual tapes, with a strict
half-rate on the original same-word physical work lower cut. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource TwoTapes.BalancedRateWindows
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

/-- Scheme for the same canonical schedule at a named wider arity.
Only the old prefix coordinates receive the old actions. -/
def originalPaperPadToArity {κ arity : Nat}
    (source : CommandSchedule (StoreTuple κ)) : CommandSchedule (StoreTuple arity) :=
  fun d => (source d).map (fun cmd i =>
    if h : i.val < κ then cmd ⟨i.val,h⟩ else .test)

theorem original_paper_pad_store_schedule_add
    {κ extra : Nat} (source : CommandSchedule (StoreTuple κ)) :
    originalPaperPadToArity (arity := κ+extra) source =
      originalPaperWidenStoreSchedule (extra := extra) source := by
  funext d
  change (source d).map (fun cmd (i : Fin (κ+extra)) =>
    if h : i.val < κ then cmd ⟨i.val,h⟩ else .test) =
    (source d).map (originalPaperWidenStoreTuple (extra := extra))
  cases item : source d with
  | none => rfl
  | some cmd =>
      apply congrArg some
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro left
        have inside : (Fin.castAdd extra left).val < κ := left.isLt
        simp only [dite_eq_left inside, originalPaperWidenStoreTuple, Fin.addCases_left]
        have same : (⟨(Fin.castAdd extra left).val, inside⟩ : Fin κ) = left :=
          Fin.ext (show (Fin.castAdd extra left).val = left.val from rfl)
        exact congrArg cmd same
      · intro right
        have outside : ¬ (Fin.natAdd κ right).val < κ :=
          Nat.not_lt.mpr (Nat.le_add_right κ right.val)
        simp only [dite_eq_right outside, originalPaperWidenStoreTuple, Fin.addCases_right]

/-- The literal larger arity version of the original half-rate
conclusion. Only a sufficiently large original paper horizon is added;
the same physical machine and fixed finite hard source remain. -/
theorem trailing_original_paper_physical_arbitrary_arity_half_log_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity)
    (wide : OriginalPaperPreWorkProgram p arity Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (virtualBlank : Γ)
    (T advNum advDen : Nat) (numPos : 0 < advNum) (denPos : 0 < advDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (originalPaperConfidenceExponent advDen) ≤ T)
    (large :
      let A := (32 * (2 * p + 4)) *
        originalStoreCappedLedgerCoefficient p β (originalPaperConfidenceExponent advDen)
      2 ^ (2 ^ max 4 (2 * A)) ≤ T)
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
          ∀ (i : Fin (m / 64)) (s : Rat), s < mkRat (advDen + 2 * advNum : Nat) (2 * advDen) →
            (rationalMaskOuterCost (fun bits => ∃ L, originalPaperPhysicalRawReferenceReportABIEvent
              wide encode virtualBlank virtualBlank
              (originalPaperPadToArity (arity := arity) source) initial
              (trailingSelectedAbsoluteOrdinal lo q (m / 64) i) L bits)).lower s) :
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
    let C := originalStoreCappedLedgerCoefficient p β g
    let A := (32 * (2 * p + 4)) * C
    ∃ x : Fin (Fintype.card Population),
      let words := originalIndexedData (p + 1) half radius H N x
      let global := samplePopTable unit (originalIndexedLabels (p + 1) half radius H N x)
      let source := paperBinaryStoreCommands N T words (sourceLeafCommand global N (4 * q))
      ∀ t : Rat, t < mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2)) →
        (cutSeries (fun k => rationalMaskOuterCost
          (fun stream => ¬ OriginalPaperPhysicalWorkSuccess
            wide encode virtualBlank
            (originalPaperPadToArity (arity := arity) source) stream initial T 0 k))).lower t := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ arity from more)
  intro g S D H N b half unit q radius Population C A
  have wideLower := trailing_original_paper_physical_wide_reference_fair_deducted_log_lower wide
    encode distinct virtualBlank T advNum advDen numPos denPos enough initial zero reset pTwo blank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse (by
      intro _S _D _H _N _b _half _unit _q _radius _Population x _words _global _query source v j _m _lo i s below
      have paper := correct x v j i s below
      rw [original_paper_pad_store_schedule_add] at paper
      exact paper)
  obtain ⟨x, paid⟩ := wideLower
  refine ⟨x, ?_⟩
  intro words global source t below
  have g3 : 3 ≤ g := Nat.le_add_left 3 advDen
  have powCost : 2 ≤ 2^g := calc
    2 = 2^1 := rfl
    _ ≤ 2^g := Nat.pow_le_pow_right (by decide) (by omega)
  have positiveC : 0 < C := by
    have first : 0 < 2 * (2^g - 1) :=
      Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (by omega))
    change 0 < 4 * (2 * (2 ^ g - 1)) *
      (2 + ((4 * (512 * (2 ^ g) ^ 2)) * (p * β + 1)) * p)
    exact Nat.mul_pos (Nat.mul_pos (by decide) first) (by omega)
  have positiveA : 0 < A :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) positiveC
  have absorb := original_paper_raw_half_rate_test A T positiveA large t below
  have sameDenom : A * (T.log2).log2 =
      ((32 * (2 * p + 4)) * (T.log2).log2) * C := by
    change (((32 * (2 * p + 4)) * C) * (T.log2).log2) =
      ((32 * (2 * p + 4)) * (T.log2).log2) * C
    ac_rfl
  rw [sameDenom] at absorb
  rw [original_paper_pad_store_schedule_add]
  exact paid t absorb

end TwoTapes.TrailingInput
