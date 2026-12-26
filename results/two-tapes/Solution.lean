module
public import TrailingOriginalPaperFiniteOrdinaryRealLogLower
public import TrailingOriginalFiniteTrailingRealLogLower
public import TrailingOriginalOrdinaryStandardFairUniqueness
public import WindowTexOriginalHierarchyMeasuredTimeHierarchyMaterial
public import WindowTexActualFiniteControllerOnlineTapeReductionMeasuredMaterial

@[expose] public section

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder MeasureTheory
open scoped ENNReal

/-- A probability measure on infinite private fair-coin streams is determined
by the mass of every literal finite-prefix cylinder. The all-zero-length
cylinder also fixes its total mass to one. -/
def FairCoinLaw (μ : Measure (Nat→Bool)) : Prop :=
  ∀ s : Nat→Bool, ∀ n : Nat,
    μ {x | ∀ i<n, x i=s i}=ENNReal.ofReal ((mkRat 1 (2^n) : Rat):ℝ)

private theorem fairCoinLaw_eq_standard (μ : Measure (Nat→Bool)) (law : FairCoinLaw μ) :
    originalOrdinaryStandardFair=μ :=by
  apply original_ordinary_standard_fair_unique μ
  intro s n
  have sets : originalOrdinaryMaskSet (FairPrefixMasks.prefixMask s n 0)={x | ∀ i<n,x i=s i}:=by
    ext x
    exact FairPrefixMasks.maskEventPred_prefix s x
  rw [sets]
  exact law s n

/-- Existence of a measure satisfying the literal fair-prefix law, not
merely uniqueness conditional on a proposed probability measure. -/
theorem fairCoinLaw_exists : ∃ μ : Measure (Nat→Bool), FairCoinLaw μ := by
  refine ⟨originalOrdinaryStandardFair,?_⟩
  intro s n
  have sets : originalOrdinaryMaskSet (FairPrefixMasks.prefixMask s n 0)={x | ∀ i<n,x i=s i}:=by
    ext x
    exact FairPrefixMasks.maskEventPred_prefix s x
  rw [←sets]
  exact original_ordinary_standard_fair_prefix_atom s n

theorem online_randomized_pointwise_lower
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (pointwiseSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ)
      (i : Fin U),
      ENNReal.ofReal ((1 : ℝ)/2 + ψ) ≤ μ {x | ∃ L,
        OriginalPaperOrdinaryPreReportEvent M blank
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) i.val L x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral μ elapsed := by
  have hFair := fairCoinLaw_eq_standard μ fair
  rw [←hFair] at pointwiseSuccess ⊢
  exact trailing_original_paper_pointwise_eventual_real_log_expected_lower_of_finite
    more pTwo M encode distinct blank initialState physicalBlank ψ positive pointwiseSuccess

theorem online_randomized_whole_transcript_lower
    {p arity : Nat} {Q Sym Γ : Type} [Finite Q] [Finite Sym] [Finite Γ]
    [DecidableEq Γ]
    (more : p < arity) (pTwo : 2 ≤ p)
    (M : OriginalPaperOrdinaryPreMachine p arity Q Sym Γ)
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (blank : Γ)
    (initialState : Q) (physicalBlank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (wholeSuccess : ∀ (U : Nat) (word : Fin U → OriginalPaperParallelAction arity Γ),
      ENNReal.ofReal ψ ≤
        μ {x | originalOrdinaryWholePreReports M blank word
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) x}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → OriginalPaperParallelAction arity Γ,
        (∀ i : Fin U, i.val + 1 = U → word i = (fun _ => (blank,.stay))) ∧
        let elapsed := originalOrdinaryExtendedActionWork M
          (originalPaperScheduleOfFiniteActionWord word)
          (originalPaperOrdinaryBlank (p := p) initialState physicalBlank) U 0
        Measurable elapsed ∧
          ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ) / (8*(A : ℝ))) ≤
            MeasureTheory.lintegral μ elapsed := by
  have hFair := fairCoinLaw_eq_standard μ fair
  rw [←hFair] at wholeSuccess ⊢
  exact trailing_original_paper_wide_eventual_real_log_expected_lower_of_finite
    more pTwo M encode distinct blank initialState physicalBlank ψ positive wholeSuccess

end TwoTapes.TrailingInput

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Strict deterministic time hierarchy with no fixed global tape count,
under the exact shifted real-log little-o hypothesis and an ordinary
finite physical unary clock constructor. -/
theorem unrestricted_tape_time_hierarchy {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (f g : Nat→Nat) (atLeastInput : ∀ n,n≤f n) (gAtLeast : ∀ n,n≤g n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (gp : 0<p) (clock : TexHierarchyPhysicalEventualConventionalClockMaterial p Q Γ g gp):
    (∀ L,TexHierarchyOrdinaryDTMaterial f L→TexHierarchyOrdinaryDTMaterial g L) ∧
      ∃ L,TexHierarchyOrdinaryDTMaterial g L ∧ ¬TexHierarchyOrdinaryDTMaterial f L :=
  texHierarchyUnrestrictedTimeHierarchyMeasuredMaterial f g atLeastInput gAtLeast little gp clock

/-- In particular the displayed real-log clock strictly separates linear
ordinary deterministic time from the larger ordinary deterministic time
class, by a language decided by a fixed finite multitape machine. -/
theorem explicit_real_tape_time_hierarchy :
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L→
      TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L) ∧
    ∃ L,TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L ∧
      ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) L := by
  obtain ⟨included,member,excluded⟩:=texHierarchyExplicitRealTimeHierarchyMeasuredMaterial
  exact ⟨included,texHierarchyPhysicalDiagonalLanguageMaterial,member,excluded⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

theorem online_two_tape_reduction
    (k g : Nat) (kPos : 0<k) (gPos : 0<g):
    ∃ (Q Sym : Type) (states symbols arena : Nat)
      (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
      (startMode : Q) (inputLetter : Fin g → Sym) (coldLetter : Sym) (blank : Fin g),
    Nonempty (OriginalPaperPreDriverPhase Q≃Fin states) ∧
    Nonempty (Sym≃Fin symbols) ∧
    Function.Injective inputLetter ∧ (∀ x,coldLetter≠inputLetter x) ∧
    (∀ st xs,P.asks st xs=false) ∧
    (∀ (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins other : CoinTable)
      (paid : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase Q)
        (Sym) (OriginalPaperParallelAction k (Fin g))),
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=
        texUnitOriginalRunWork (originalPaperPreDriver P) source other paid start) ∧
    ∃ C : ℝ,0≤C ∧
    ∀ (ordinary : Int→Fin g) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
      (coins : CoinTable) (n : Nat),0<n →
      (∀ i<n,∃ cmd,source i=some cmd) →
      let start : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)):=
        ⟨⟨⟨.working startMode,fun i=>if i=0 then (0:Int) else 0,0,0⟩,
          fun z=>some (if z.1=0 then inputLetter (ordinary z.2) else coldLetter)⟩,0,none⟩
      let initial : TexActualVirtualRecordMaterial k g:=⟨fun j z=>if j.val=0 then ordinary z else blank,fun _=>0⟩
      ∃ paid mid before logicalMid past,
        texActualVirtualRun source n 0 initial=some (logicalMid,past) ∧
        before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] ∧
        runTrailingToReply (originalPaperPreDriver P) source coins (n+1) paid start=some (mid,before) ∧
        texUnitOriginalRunWork (originalPaperPreDriver P) source coins before.length start=some (mid,before) ∧
        mid.cursor=n ∧ mid.work.header.ordinal=n+1 ∧
        (∃ m : Q,mid.work.header.control=.inputReady m) ∧
        texActualEventIntakeCount (texActualPhysicalEventTrace before)=n ∧
        texActualEventReplyCount (texActualPhysicalEventTrace before)=n+1 ∧
        (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<n) ∧
        (before.length:ℝ)≤C*originalPaperRealRoundRate (n:ℝ) ∧
        (∀ row∈before,∀ i,-Int.ofNat ((4*arena)*n)≤row.workHeadsBefore i ∧
          row.workHeadsBefore i≤Int.ofNat ((4*arena)*n)) ∧
        (∀ i,-Int.ofNat ((2*arena)*(n+1))≤mid.work.header.heads i ∧
          mid.work.header.heads i≤Int.ofNat ((2*arena)*(n+1))) ∧
        ∃ count : Nat,count≤(16*arena+2)*n ∧ ∃ locate : Fin count→Cell 2,
          ∀ t≤before.length,∀ here rs,
            texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,rs) →
            ∀ i,∃ j,locate j=(i,here.work.header.heads i) :=
  texActualFiniteControllerOnlineTapeReductionMeasuredMaterial k g kPos gPos

end TwoTapes.Physical.Preparation

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder MeasureTheory
open scoped ENNReal

theorem binary_stores_pointwise_lower
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (correct :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ∀ d cmd, d < U → source d = some cmd →
          ENNReal.ofReal ((1 : ℝ)/2+ψ) ≤ μ {bits | ∃ L,
            pureSerialObservedCorrectEvent M
              ⟨source,d,trailingInitial start,fun i =>
                originalVirtualStoreLogicalReply (cmd i)
                  (originalTrailingStoreStackAt source i d)⟩ L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral μ work := by
  have hFair := fairCoinLaw_eq_standard μ fair
  rw [←hFair] at correct ⊢
  exact original_trailing_eventual_real_log_expected_lower_of_finite M pTwo initialState blank ψ positive correct

theorem binary_stores_whole_transcript_lower
    {p : Nat} {Q Sym : Type} [Finite Q] [Finite Sym]
    (M : TrailingMachine p Q (StoreTuple (p+1)) Sym (Fin (p+1) → Bool))
    (pTwo : 2 ≤ p) (initialState : Q) (blank : Sym)
    (μ : Measure (Nat→Bool)) (fair : FairCoinLaw μ)
    (ψ : ℝ) (positive : 0 < ψ)
    (joint :
      let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
      ∀ U (word : Fin U → StoreTuple (p+1)),
        let source := originalTrailingStoreScheduleOfWord word
        OriginalTrailingValidStoreSchedule source U →
        ENNReal.ofReal ψ ≤ μ {bits | ∃ L,
          originalTrailingWholeStoreAtCap M source start U L bits}) :
    ∃ A U0 : Nat, 0 < A ∧ ∀ U : Nat, U0 ≤ U →
      ∃ word : Fin U → StoreTuple (p+1),
        let source := originalTrailingStoreScheduleOfWord word
        let start : ReplayState p Q Sym := ⟨⟨initialState,fun _ => 0,0,0⟩,fun _ => some blank⟩
        OriginalTrailingValidStoreSchedule source U ∧
        let work := originalTrailingExtendedSerialWork M source U 0 (trailingInitial start)
        Measurable work ∧
        ENNReal.ofReal (originalPaperRealRoundRate (U : ℝ)/(8*(A : ℝ))) ≤
          MeasureTheory.lintegral μ work := by
  have hFair := fairCoinLaw_eq_standard μ fair
  rw [←hFair] at joint ⊢
  exact original_trailing_whole_eventual_real_log_expected_lower_of_finite M pTwo initialState blank ψ positive joint

end TwoTapes.TrailingInput
