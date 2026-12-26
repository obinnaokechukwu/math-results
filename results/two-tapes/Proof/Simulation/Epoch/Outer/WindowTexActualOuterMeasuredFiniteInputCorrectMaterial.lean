module
public import WindowTexActualOuterMeasuredPrefixAllShortCorrectMaterial
public import WindowTexActualFiniteCommandExtensionMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- A finite actual input list determines its own exact short
source and explicit legal auxiliary extension. The actual
measured prefix on that extension gives all T+1 required replies
without consulting any padding command. -/
theorem texActualOuterMeasuredFiniteInputCorrectMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (commands : List (OriginalPaperParallelAction k (Fin g))) (blank : Fin g) (coins : CoinTable)
    (price arena paid : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (clock : texEpochPreDriverCursorClock start) :
    let T:=commands.length
    let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial blank)
    let short:=texActualFiniteCommandSourceMaterial commands
    TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees →
    ∃ mid before after logicalMid past,
      runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) short coins before.length start=some (mid,before) ∧
      rows=before++after ∧ mid.cursor=T ∧ mid.work.header.ordinal=T+1 ∧
      (∃ q : Q,mid.work.header.control=.inputReady q) ∧
      texActualEventIntakeCount (texActualPhysicalEventTrace before)=T ∧
      texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1 ∧
      (∀ r∈before,∀ seen,r.consulted=some seen→seen.position<T) ∧
      texActualVirtualRun short T 0 initial=some (logicalMid,past) ∧
      before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport logicalMid] :=by
  intro T extended short measured
  have same : ∀ i<T,extended i=short i:=
    (texActualFiniteCommandExtensionAgreementMaterial commands (texActualFiniteParallelPaddingMaterial blank)).1
  exact texActualOuterMeasuredPrefixAllShortCorrectMaterial P extended short coins price arena paid T
    origin start finish rows initial current reports trees clock measured same

end TwoTapes.Physical.Preparation
