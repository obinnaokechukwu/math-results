module
public import WindowTexActualUnit13EndpointMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The actual returned unit data as one witness, avoiding a
nested existential elimination in dependent selected factories.
No condition on the data is built into the structure; the
actual original unit receipt proves the accompanying predicate. -/
structure TexActualUnit13RunWitnessMaterial (q v a b k g : Nat) where
  finish : Configuration q a b
  virt : Fin v
  ord : Nat
  coin : Nat
  cursor : Nat
  latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  logicalOut : TexActualVirtualRecordMaterial k g
  tree : ClockTree

theorem texActualUnit13PackedWitnessFromReceiptMaterial
    {q u v a b k g:Nat}{OA OB:Type}
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))(coins:CoinTable)
    (returned:Fin q)(read:Fin b→Fin k→Fin g)(marked:Fin b→Fin k→Bool)
    (token first last:Fin b→Bool) (permanentA:Option (TexTwoTapeOriginalWord a b)→OA)
    (stationaryB:Option (TexTwoTapeOriginalWord a b)→OB)(recordLeft:Fin b→Bool)
    (epochStart price row K S:Nat)(A1 Bp:Int)
    (c:Configuration q a b)(logical:TexActualVirtualRecordMaterial k g)
    (ctrl:Fin v)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB:Int→Prop)
    (actual:TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row 0 K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB):
    ∃ witness : TexActualUnit13RunWitnessMaterial q v a b k g,
      TexActualUnit13EndpointMaterial P source coins returned read marked token permanentA stationaryB recordLeft
        epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB
        witness.finish witness.virt witness.ord witness.coin witness.cursor witness.latch witness.rows witness.logicalOut witness.tree :=by
  obtain ⟨finish,virt,ord,co,cur,lat,rows,out,tree,actualUnit⟩:=
    texActualUnit13EndpointFromReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
      epochStart price row K S A1 Bp c logical ctrl ordinal coin cursor latch ownsA ownsB actual
  exact ⟨⟨finish,virt,ord,co,cur,lat,rows,out,tree⟩,actualUnit⟩

end TwoTapes.Physical.Preparation
