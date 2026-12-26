module
public import WindowTexActualVirtualRunPrefixSplitMaterial
public import WindowTexActualPhysicalCutReplyValuesMaterial
public import WindowTexActualOuterMeasuredPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The report following exactly T short-source commands depends
on no command at T. Split only the already measured extended
virtual run, then transport its real T-command prefix. -/
theorem texActualVirtualShortSourcePendingReportMaterial {k g : Nat}
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (N T : Nat) (initial finish : TexActualVirtualRecordMaterial k g)
    (reports : List (Fin k→Fin g))
    (actual : texActualVirtualRun extended N 0 initial=some (finish,reports))
    (cover : T+1≤N) (same : ∀ i<T,extended i=short i) :
    ∃ mid past,
      texActualVirtualRun short T 0 initial=some (mid,past) ∧
      reports.take (T+1)=past++[texActualVirtualPreReport mid] :=by
  let n:=N-(T+1)
  have count : N=T+(n+1):=by dsimp [n]; omega
  have full : texActualVirtualRun extended (T+(n+1)) 0 initial=some (finish,reports):=by
    rw [←count]
    exact actual
  obtain ⟨mid,left,right,pre,post,whole⟩:=texActualVirtualRunSplitMaterial extended T (n+1) 0 initial finish reports full
  rw [Nat.zero_add] at post
  have same' : ∀ i<T,extended (0+i)=short (0+i):=by simpa only [Nat.zero_add] using same
  have preShort : texActualVirtualRun short T 0 initial=some (mid,left):=
    (texActualVirtualRunSameSourcePrefixMaterial extended short T 0 initial same').symm.trans pre
  have len:=(texActualVirtualRunLengthAndHeadEnvelope extended T 0 initial mid left pre).1
  cases available : extended T with
  | none => simp [texActualVirtualRun,available] at post
  | some cmd =>
    let next:=texActualVirtualRound mid cmd
    cases suffix : texActualVirtualRun extended n (T+1) next with
    | none => simp [texActualVirtualRun,available,next,suffix] at post
    | some pair =>
      obtain ⟨last,tail⟩:=pair
      have eq : (last,texActualVirtualPreReport mid::tail)=(finish,right):=
        Option.some.inj (by simpa only [texActualVirtualRun,available,next,suffix,Option.map_some] using post)
      have rowEq : right=texActualVirtualPreReport mid::tail:=(congrArg Prod.snd eq).symm
      refine ⟨mid,left,preShort,?_⟩
      have all : reports=(left++[texActualVirtualPreReport mid])++tail:=by
        rw [whole,rowEq,List.append_assoc]
        rfl
      have measure : (left++[texActualVirtualPreReport mid]).length=T+1:=by simp only [List.length_append,List.length_singleton,len]
      rw [all,←measure]
      exact List.take_left

/-- The actual physical row prefix contains the genuine T+1 short
source virtual replies, including the pending pre-report. This uses
one measured dyadic prefix and its own physical prefix, not a newly
selected execution or an assumption about the next command. -/
theorem texActualOuterPhysicalShortSourceReplyCorrectMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena s paid T : Nat) (origin : Fin 2→Int)
    (start finish : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (before after : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (measured : TexActualOuterMeasuredPrefixMaterial P extended coins price arena s paid origin start finish (before++after) initial current reports trees)
    (cover : T+1≤epochTotal s) (same : ∀ i<T,extended i=short i)
    (count : texActualEventReplyCount (texActualPhysicalEventTrace before)=T+1) :
    ∃ mid past,
      texActualVirtualRun short T 0 initial=some (mid,past) ∧
      before.filterMap TrailingReport.reply=past++[texActualVirtualPreReport mid] :=by
  obtain ⟨mid,past,actual,rows⟩:=texActualVirtualShortSourcePendingReportMaterial extended short (epochTotal s) T initial current reports measured.actualVirtual cover same
  have physical:=texActualPhysicalCutReplyValuesMaterial extended 0 reports before after T measured.actualEvents count
  exact ⟨mid,past,actual,physical.trans rows⟩

end TwoTapes.Physical.Preparation
