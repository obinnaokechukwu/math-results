module

public import TrailingOriginalPaperWideWholeTranscriptCappedPopulation
public import TrailingOriginalPaperWholeTranscriptNormalizedLowerCut
public import TrailingOriginalPaperPhysicalWideProjectionCertificate
public import TrailingOriginalPaperPhysicalOrdinaryChronology
public import TrailingOriginalOrdinaryStandardFairWorkExpectation
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! The original whole-transcript-success clause on the literal
ordinary p-tape simulator of any actual arity greater than p. The expected work
is the actual standard extended integral, not a new probability law. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube
open TwoTapes.WindowList TwoTapes.FixedGridRareArithmetic
open FairPrefixMasks FairRationalCut

private theorem original_wide_whole_expected_rational_threshold
    (a : Rat) (e : ℝ≥0∞)
    (tests : ∀ q : Rat, 0 ≤ q → q < a → originalOrdinaryFairRationalValue q < e) :
    originalOrdinaryFairRationalValue a ≤ e := by
  by_contra denied
  have below : e < originalOrdinaryFairRationalValue a := lt_of_not_ge denied
  have finite : e ≠ ⊤ := ne_of_lt (lt_of_lt_of_le below le_top)
  have gap : e.toReal < (a : ℝ) :=
    (ENNReal.lt_ofReal_iff_toReal_lt finite).mp below
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn gap
  have nonnegReal : 0 ≤ (q : ℝ) :=
    le_of_lt (lt_of_le_of_lt ENNReal.toReal_nonneg lo)
  have nonneg : 0 ≤ q := Rat.cast_nonneg.mp nonnegReal
  have belowA : q < a := Rat.cast_lt.mp hi
  have impossible : (q : ℝ) < e.toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal nonnegReal finite).mp (tests q nonneg belowA)
  exact (not_lt_of_ge lo.le) impossible

theorem trailing_original_paper_standard_ordinary_wide_whole_transcript_expected_lower
    {p arity β c : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (more : p < arity)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ) (encode : Bool → Γ)
    (distinct : encode false ≠ encode true) (blank : Γ)
    (T psiNum psiDen : Nat) (numPos : 0 < psiNum) (denPos : 0 < psiDen)
    (enough : originalTrailingTwoModeTCutoff p β ((c+2)+2*(p+1))
      (FairRationalCut.originalPaperConfidenceExponent psiDen) ≤ T)
    (large :
      (2 : Nat) ^ (2 ^ (max 4 (2 * ((32 * (2 * p + 4)) *
          (originalStoreCappedLedgerCoefficient p β (FairRationalCut.originalPaperConfidenceExponent psiDen)))))) ≤ T)
    (pTwo : 2 ≤ p) (initialState : Q) (physicalBlank : Sym)
    (controlCode : OriginalPaperOrdinaryHeldControl arity Q Γ → BitVec c)
    (symbolCode : Sym → BitVec β)
    (readControl : BitVec c → Option (OriginalPaperOrdinaryHeldControl arity Q Γ))
    (readSymbol : BitVec β → Option Sym)
    (controlInverse : ∀ x, readControl (controlCode x) = some x)
    (symbolInverse : ∀ x, readSymbol (symbolCode x) = some x)
    (wholeSuccess : ∀ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      originalOrdinaryFairRationalValue (mkRat psiNum psiDen) ≤
        originalOrdinaryStandardFair {x | originalOrdinaryWholePreReports M blank word
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) x}) :
    ∃ word : Fin (T+1) → OriginalPaperParallelAction arity Γ,
      (word ⟨T,Nat.lt_succ_self T⟩ = fun _ => (blank,.stay)) ∧
      let elapsed := originalOrdinaryExtendedActionWork M
        (originalPaperScheduleOfFiniteActionWord word)
        (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) (T+1) 0
      Measurable elapsed ∧
        originalOrdinaryFairRationalValue (mkRat (T * (T.log2 + 1) : Nat)
          (2 * (((32 * (2 * p + 4)) *
          (originalStoreCappedLedgerCoefficient p β (FairRationalCut.originalPaperConfidenceExponent psiDen))) * (T.log2).log2))) ≤
          MeasureTheory.lintegral originalOrdinaryStandardFair elapsed := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ arity from more)
  let A : Nat := ((32 * (2 * p + 4)) *
          (originalStoreCappedLedgerCoefficient p β (FairRationalCut.originalPaperConfidenceExponent psiDen)))
  let start := originalPaperOrdinaryBlank (p := p) initialState physicalBlank
  have zero : start.header.ordinal = 0 := rfl
  have reset : start.header.nextCoin = 0 := rfl
  let g : Nat := FairRationalCut.originalPaperConfidenceExponent psiDen
  let G : Nat := 2 ^ g
  let factor := 2 * (G - 1)
  have hg : 3 ≤ g := Nat.le_add_left 3 psiDen
  have gpow : g < G := Nat.lt_pow_self (n := g) (a := 2) Nat.one_lt_two
  have gexact : g = psiDen + 3 := rfl
  have dlt : psiDen < factor := by
    unfold factor
    omega
  have factorPos : 0 < factor := Nat.lt_trans denPos dlt
  have greater : factor ≤ psiNum * factor := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right factor numPos
  have reciprocal : mkRat (1 : Nat) factor < mkRat psiNum psiDen :=
    FairRationalCut.original_paper_mkRat_lt_of_cross 1 factor psiNum psiDen factorPos denPos
      (by simpa only [Nat.one_mul] using Nat.lt_of_lt_of_le dlt greater)
  have nonnegRat : (0 : Rat) ≤ mkRat (1 : Nat) factor := by
    have compare := FairRationalCut.original_paper_mkRat_le_of_cross 0 1 1 factor (by decide) factorPos (by simp)
    have nz : mkRat (0 : Nat) 1 = (0 : Rat) := rfl
    rw [nz] at compare
    exact compare
  have smaller : originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
      originalOrdinaryFairRationalValue (mkRat psiNum psiDen) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Rat.cast_nonneg.mpr nonnegRat)).mpr (Rat.cast_lt.mpr reciprocal)
  have jointEvery (w : Fin (T+1) → OriginalPaperParallelAction ((p+1)+extra) Γ) :
      originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
        originalOrdinaryStandardFair {x | originalOrdinaryWholePreReports M blank w start x} :=
    smaller.trans_le (wholeSuccess w)
  let S := horizonS T
  let D := 2 ^ ceilBinaryLog S
  let H := lowerDepth S p
  let N := 2 ^ S
  let b := branching p D
  let half := b / 2
  let unit := (2 ^ lowerLeafExponent S p) / (4*b)
  let radius := labelRadius p D
  let Population := OriginalDataLabelPopulation (p+1) half radius H N
  have originalParams := trailing_original_paper_log_parameters p β ((c+2)+2*(p+1)) g T enough hg
  obtain ⟨unitPos,hb,_group,_canonical,swing,_late,_extent,_dyadicRoof,_arityRoof,
      _fits,_leafSize,leafDiv,queryWidth,covered,_hH,_granular,_leafHalf,_halfEnough,
      _etaScale,_etaCut,_listCut,_Fpos,_Cpos,_logPaid⟩ := originalParams
  have positive : 0 < T :=
    Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < (2 : Nat))) (Nat.le_trans
      (Nat.le_add_right N N) covered)
  let sample (i : Fin (Fintype.card Population)) := originalIndexedLabels (p+1) half radius H N i
  let data (i : Fin (Fintype.card Population)) := originalIndexedData (p+1) half radius H N i
  let wide := originalPaperOrdinaryPreProgram M
  let program := originalPaperRestrictVirtualArity (κ := p+1) (extra := extra) wide blank
  let held := originalPaperOrdinaryHold (κ := (p+1)+extra) (Γ := Γ) none start
  have zeroHeld : held.header.ordinal = 0 := zero
  have resetHeld : held.header.nextCoin = 0 := reset
  have actual := original_paper_wide_whole_transcript_common_ambient_population (κ := p+1) (extra := extra)
    M encode distinct blank start zero reset T unit factor positive factorPos unitPos hb swing
      leafDiv queryWidth covered sample data jointEvery
  obtain ⟨source,supplied,paid⟩ := trailing_original_paper_whole_transcript_normalized_lower_cut
    program encode blank held zeroHeld resetHeld T g hg pTwo enough large physicalBlank
    controlCode symbolCode readControl readSymbol controlInverse symbolInverse actual
  let rate := mkRat (T * (T.log2 + 1) : Nat) (2 * (A * (T.log2).log2))

  let padded := originalPaperWidenStoreSchedule (extra := extra) source
  have suppliedWide (d : Nat) (inside : d < T) : (padded d).isSome = true := by
    change ((source d).map (originalPaperWidenStoreTuple (extra := extra))).isSome = true
    rw [Option.isSome_map]
    exact supplied d inside
  have exactClock (k : Nat) (stream : Nat → Bool) :
      OriginalPaperOrdinaryPhysicalWorkSuccess M encode blank padded stream start T 0 k ↔
        OriginalPaperPhysicalWorkSuccess program encode blank source stream held T 0 k :=
    (original_paper_ordinary_work_success_iff_normalized M encode blank padded stream start T 0 k).trans
      (original_paper_actual_wide_work_success_certificate wide encode blank source held stream T 0 k)
  have reindex : (fun k => rationalMaskOuterCost (fun stream =>
        ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode blank padded stream start T 0 k)) =
      (fun k => rationalMaskOuterCost (fun stream =>
        ¬ OriginalPaperPhysicalWorkSuccess program encode blank source stream held T 0 k)) := by
    funext k
    exact rationalMaskOuterCost_congr (fun stream => not_congr (exactClock k stream))
  have actualCut :
      ∀ t : Rat, t < rate →
        (cutSeries (fun k => rationalMaskOuterCost (fun stream =>
          ¬ OriginalPaperOrdinaryPhysicalWorkSuccess M encode blank padded stream start T 0 k))).lower t := by
    rw [reindex]
    exact paid
  obtain ⟨word,dummy,measurable,realCut⟩ :=
    original_ordinary_standard_work_of_supplied_prefix M encode blank start zero T positive
      padded suppliedWide rate actualCut
  exact ⟨word,dummy,measurable,original_wide_whole_expected_rational_threshold rate _ realCut⟩

end TwoTapes.TrailingInput
