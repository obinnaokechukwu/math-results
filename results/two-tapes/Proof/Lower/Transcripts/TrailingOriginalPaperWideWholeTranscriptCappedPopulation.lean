module

public import TrailingOriginalOrdinaryStandardFairWholeTranscript
public import TrailingOriginalPaperOrdinaryWholeTranscriptRaw
public import TrailingOriginalPaperWholeRawSerialOutcome
public import TrailingOriginalSerialJointOutcomeStandardCensus
public import TrailingOriginalSerialJointTranscriptAmbientRows
public import TrailingOriginalPaperPhysicalWideProjectionCertificate

@[expose] public section

/-! The true conventional joint report guarantee yields one finite
cap shared by the original whole input population, and the actual
selected-transcript mass on its original indexed rectangles. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource TwoTapes.AdaptiveCube

theorem original_paper_wide_whole_transcript_common_ambient_population
    {p κ extra half H r N n : Nat} {Q Sym Γ : Type} [DecidableEq Γ]
    (M : OriginalPaperOrdinaryPreMachine p (κ+extra) Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initial : ReplayState p Q Sym) (zero : initial.header.ordinal = 0)
    (reset : initial.header.nextCoin = 0) (T unit factor : Nat)
    (positive : 0 < T) (factorPos : 0 < factor) (unitPos : 0 < unit)
    (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (covered : N + N ≤ T)
    (sample : Fin n → LabelTreeSample half (Fin κ → Fin r) H)
    (data : Fin n → Fin κ → Fin N → Bool)
    (jointEveryWord : ∀ word : Fin (T+1) → OriginalPaperParallelAction (κ+extra) Γ,
      originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor) <
        originalOrdinaryStandardFair {x | originalOrdinaryWholePreReports M blank word initial x}) :
    let q := (2 * half) * unit
    let wide := originalPaperOrdinaryPreProgram M
    let program := originalPaperRestrictVirtualArity (κ := κ) (extra := extra) wide blank
    let original := originalPaperStorePreAdapter program encode blank
    let start := originalPaperPhysicalLift
      (@OriginalPaperStorePortPhase.boot (OriginalPaperOrdinaryHeldControl (κ+extra) Q Γ) κ)
      (originalPaperOrdinaryHold (κ := κ+extra) (Γ := Γ) none initial)
    ∃ K, let ws := words (T*K)
      ∀ i : Fin n, ws.length ≤ factor * indexEventCount (fun d : Fin ws.length =>
        trailingOriginalSelectedTranscriptAtCap (b := 2 * half) (H := H) original
          (trailingLiteralAmbientCoinTable T ws d) T K q (data i)
          (samplePopTable unit (sample i)) start) := by
  classical
  intro q wide program original start
  let hold := originalPaperOrdinaryHold (κ := κ+extra) (Γ := Γ) none initial
  let source (i : Fin n) := paperBinaryStoreCommands N T (data i)
    (sourceLeafCommand (samplePopTable unit (sample i)) N (4*q))
  have supplied (i : Fin n) (d : Nat) (inside : d < T) : (source i d).isSome = true := by
    unfold source paperBinaryStoreCommands
    rw [ite_eq_left inside]
    split
    · rfl
    · split <;> rfl
  let padded (i : Fin n) := originalPaperWidenStoreSchedule (extra := extra) (source i)
  have suppliedWide (i : Fin n) (d : Nat) (inside : d < T) :
      (padded i d).isSome = true := by
    change ((source i d).map (originalPaperWidenStoreTuple (extra := extra))).isSome = true
    rw [Option.isSome_map]
    exact supplied i d inside
  let certified (i : Fin n) :=
    original_paper_ordinary_fixed_whole_word_raw M encode blank (padded i) initial zero T (suppliedWide i)
  let hardWord (i : Fin n) := Classical.choose (certified i)
  let target := originalOrdinaryFairRationalValue (mkRat (1 : Nat) factor)
  obtain ⟨K,cap⟩ := original_ordinary_standard_whole_pre_reports_common_population_cap
    M blank hardWord initial target (fun i => jointEveryWord (hardWord i))
  have zHold : hold.header.ordinal = 0 := zero
  have zStart : start.header.ordinal = 0 := zero
  have rStart : (trailingInitial (Cmd := StoreTuple κ) start).work.header.nextCoin = 0 := reset
  refine ⟨K,?_⟩
  intro ws i
  let accept := trailingOriginalSelectedOutcomeBit (p := p) (b := 2 * half) (H := H) (Sym := Sym)
    (Q := OriginalPaperStorePortPhase (OriginalPaperOrdinaryHeldControl (κ+extra) Q Γ) κ)
    q (data i) (samplePopTable unit (sample i))
  let stored (x : Nat → Bool) := runTrailingSerialToReply original
    (source i) x T K 0 (trailingInitial start)
  have inclusion : {x | originalOrdinaryWholePreReportsAtCap M blank (hardWord i) initial K x} ⊆
      {x | accept (stored x) = true} := by
    intro x hit
    have rawWide := (Classical.choose_spec (certified i)).2.2 K x hit
    have raw (d : Nat) (lt : d < T) :
        originalPaperPhysicalRawReferenceReportABIEvent program encode blank blank
          (source i) hold d K x :=
      original_paper_actual_wide_reference_certificate wide encode blank (source i) hold d K x
        (rawWide d lt)
    exact original_paper_canonical_whole_raw_implies_serial_outcome
      program encode distinct blank hold zHold x K T unit positive unitPos hb swing
      leafDiv queryWidth covered (sample i) (data i) raw
  have funded : target < originalOrdinaryStandardFair {x | accept (stored x) = true} :=
    lt_of_lt_of_le (cap i) (measure_mono inclusion)
  have counted := trailing_original_serial_joint_outcome_standard_census
    original (source i) T K factor factorPos (trailingInitial start) accept funded
  exact trailing_original_joint_serial_census_pays_ambient_rows original T K q factor
    (data i) (samplePopTable unit (sample i)) start zStart rStart queryWidth covered counted

end TwoTapes.TrailingInput
