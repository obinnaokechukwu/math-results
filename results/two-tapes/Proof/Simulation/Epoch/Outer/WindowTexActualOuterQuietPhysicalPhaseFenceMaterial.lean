module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualVirtualEventChronologyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Turn the actual measured physical opening or closing run
and its native quiet Work prefix into the exact outer ledger
Work, no-event and every-successful-prefix fence inputs.
Every here state is identified with the literal measured
physical configuration by functional Work equality. -/
theorem texActualOuterQuietPhysicalPhaseFenceMaterial {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (arena s paid : Nat) (origin : Fin 2→Int)
    (R : Nat→Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (physical : ∀ t≤paid,
      TexActualOuterEpochArenaWithinMaterial (origin 0) arena (2^s) (R t).headA ∧
      TexActualOuterEpochArenaWithinMaterial (origin 1) arena (2^s) (R t).headB)
    (work : ∀ t≤paid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=
      some (texActualNonrootPhysicalWrap (u:=u) (R t) virt ord co cur lat,texTwoTapeOriginalQuietReports R cur ord 0 t)) :
    let finish:=texActualNonrootPhysicalWrap (u:=u) (R paid) virt ord co cur lat
    let rows:=texTwoTapeOriginalQuietReports (Cmd:=OriginalPaperParallelAction k (Fin g)) (Reply:=Fin k→Fin g) R cur ord 0 paid
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (finish,rows) ∧
    texActualPhysicalEventTrace rows=[] ∧
    ∀ t≤paid,∀ here rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (here,rs) →
      TexActualOuterEpochHeadFenceMaterial origin arena s here.work.header.heads :=by
  intro finish rows
  refine ⟨work paid le_rfl,texActualQuietWorkNoVirtualEvents R cur ord 0 paid,?_⟩
  intro t ht here rs actual
  have pairEq:=Option.some.inj ((work t ht).symm.trans actual)
  have hereEq : texActualNonrootPhysicalWrap (u:=u) (R t) virt ord co cur lat=here:=congrArg Prod.fst pairEq
  rw [←hereEq]
  intro i
  have h:=physical t ht
  have choices : ∀ j : Fin 2,j=0∨j=1:=by decide
  rcases choices i with e|e
  · subst i
    exact h.1
  · subst i
    exact h.2

end TwoTapes.Physical.Preparation
