module
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Exact full cold-unit Work composition on one chosen split
program, with a real 16-paid old opening and 13-paid unit
service and 15-paid old closing. Both quiet segments are
derived from their actually measured physical nozero/ownership
prefixes; the middle is the one actual unit Work occurrence.
No second child or future physical trajectory is elected. -/
theorem texActualColdUnit44MeasuredWorkJoinMaterial {q u v a b k g : Nat}
    (S : Table q a b) (zero returned : Fin q)
    (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (seed finish : Configuration q a b) (fixed virt : Fin v)
    (ordinal coin cursor ord co cur : Nat)
    (latch lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (ownsA ownsB : Int→Prop)
    (openAway : ∀ t<16,(run S seed t).state≠zero)
    (openOwned : ∀ t≤16,ownsA (run S seed t).headA∧ownsB (run S seed t).headB)
    (closeAway : ∀ t<15,(run S finish t).state≠zero)
    (closeOwned : ∀ t≤15,ownsA (run S finish t).headA∧ownsB (run S finish t).headB) :
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let R:=run S seed
    let Q:=run S finish
    let wrap (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x fixed ordinal coin cursor latch
    let after (x : Configuration q a b):=texActualNonrootPhysicalWrap (u:=u) x virt ord co cur lat
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 13 (wrap (R 16))=some (after finish,rows) →
    (∀ t≤13,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap (R 16))=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins 44 (wrap seed)=
      some (after (Q 15),(texTwoTapeOriginalQuietReports R cursor ordinal 0 16++rows)++texTwoTapeOriginalQuietReports Q cur ord 0 15) ∧
    (∀ t≤44,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) :=by
  intro P R Q wrap after actual serviceOwned
  have preQuiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed seed source coins ordinal coin cursor 16 latch openAway
  have postQuiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit virt finish source coins ord co cur 15 lat closeAway
  have preFence : ∀ t≤16,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1) :=by
    intro t ht z rs runAt
    have eq : wrap (R t)=z:=congrArg Prod.fst (Option.some.inj ((preQuiet t ht).symm.trans runAt))
    rw [←eq]
    exact openOwned t ht
  have postFence : ∀ t≤15,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (after finish)=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1) :=by
    intro t ht z rs runAt
    have eq : after (Q t)=z:=congrArg Prod.fst (Option.some.inj ((postQuiet t ht).symm.trans runAt))
    rw [←eq]
    exact closeOwned t ht
  have prepService:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins 16 13 (wrap seed) (wrap (R 16)) (after finish)
    (texTwoTapeOriginalQuietReports R cursor ordinal 0 16) rows
    (fun z=>ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))
    (preQuiet 16 le_rfl) actual preFence serviceOwned
  exact texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins (16+13) 15 (wrap seed) (after finish) (after (Q 15))
    (texTwoTapeOriginalQuietReports R cursor ordinal 0 16++rows) (texTwoTapeOriginalQuietReports Q cur ord 0 15)
    (fun z=>ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))
    prepService.1 (postQuiet 15 le_rfl) prepService.2 postFence

end TwoTapes.Physical.Preparation
