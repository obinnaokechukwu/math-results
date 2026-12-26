module
public import WindowTexActualRunWorkReplaysConsultedSourceMaterial
public import WindowTexActualOuterMeasuredPrefixAllShortCorrectMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The original finite short-source execution's actual visited
head positions, including the final pending-reply state, lie in
the same bounded arena as the attained extended dyadic prefix.
This strengthens the report-row fence to every paid prefix.
The replacement schedule is consulted only below the real T. -/
theorem texActualOuterShortCutAllVisitSpaceMaterial {Q Sym : Type} {k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k Q Sym (Fin g))
    (extended short : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (price arena paid T : Nat) (origin : Fin 2→Int)
    (start finish mid : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
    (rows before : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial current : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (measured : TexActualOuterMeasuredPrefixMaterial P extended coins price arena (1+(T+1).log2) paid origin start finish rows initial current reports trees)
    (same : ∀ i<T,extended i=short i)
    (cut : runTrailingToReply (originalPaperPreDriver P) short coins (T+1) paid start=some (mid,before))
    (consults : ∀ row∈before,∀ seen,row.consulted=some seen→seen.position<T) :
    (∀ t≤before.length,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) short coins t start=some (here,rs) →
      ∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i ∧
        here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) ∧
    (∀ i,origin i-Int.ofNat ((2*arena)*(T+1))≤mid.work.header.heads i∧
      mid.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1))) :=by
  let M:=originalPaperPreDriver P
  obtain ⟨_,length,shortWork⟩:=texEpochFirstReplyCutExactWorkAndOrdinal M short coins (T+1) paid cut
  have scale:=(texEpochActualNextReportDyadicHorizon T).2.2
  have arenaScale : arena*2^(1+(T+1).log2)≤(2*arena)*(T+1):=calc
    _≤arena*(2*(T+1)):=Nat.mul_le_mul_left arena scale
    _=_:=by ring
  have cast : Int.ofNat (arena*2^(1+(T+1).log2))≤Int.ofNat ((2*arena)*(T+1)):=Int.ofNat_le.mpr arenaScale
  have space (t : Nat) (cap : t≤before.length)
      (here : TrailingState 2 (OriginalPaperPreDriverPhase Q) Sym (OriginalPaperParallelAction k (Fin g)))
      (rs : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (actual : texUnitOriginalRunWork M short coins t start=some (here,rs)) (i : Fin 2) :
      origin i-Int.ofNat ((2*arena)*(T+1))≤here.work.header.heads i∧
      here.work.header.heads i≤origin i+Int.ofNat ((2*arena)*(T+1)):=by
    have full : texUnitOriginalRunWork M short coins (t+(before.length-t)) start=some (mid,before):=by
      rw [show t+(before.length-t)=before.length by omega]
      exact shortWork
    obtain ⟨atPrefix,past,future,pre,_,eq⟩:=texActualRunWorkSplitAtMaterial M short coins t (before.length-t) full
    have other:=texActualRunWorkReplaysConsultedSourceMaterial M short extended coins t pre (by
      intro row hr seen seenEq
      have member : row∈before:=by rw [eq]; exact List.mem_append.mpr (Or.inl hr)
      exact (same seen.position (consults row member seen seenEq)).symm)
    have state : atPrefix=here:=congrArg Prod.fst (Option.some.inj (pre.symm.trans actual))
    have bound:=measured.prefixFence t (cap.trans length) atPrefix past other i
    change origin i-Int.ofNat (arena*2^(1+(T+1).log2))≤atPrefix.work.header.heads i∧
      atPrefix.work.header.heads i≤origin i+Int.ofNat (arena*2^(1+(T+1).log2)) at bound
    rw [state] at bound
    omega
  exact ⟨space,space before.length le_rfl mid before shortWork⟩

end TwoTapes.Physical.Preparation
