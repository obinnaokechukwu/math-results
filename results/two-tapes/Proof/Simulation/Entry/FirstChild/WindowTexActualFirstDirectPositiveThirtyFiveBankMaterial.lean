module
public import WindowTexActualFirstDirectPositivePreparedThirtyFiveMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal fixed positive35 table from the actual measured parent,
Bc arm, header11 and deposit-return10. All selectors fixed at compile
time. No runtime s/e/m or future trace controls table construction. -/
def texActualFirstDirectPositiveThirtyFiveBankMaterial {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<2*(p*(UnitRulerB b)))
    (hm : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hbHeader : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (home live low high originalLast guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowDecode : (Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h)→Bool) :
    Table 35 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let hr := texEpochRecordGuidePos hg
  let H := texChildHeaderPackedWriter hh
  let donor := fun w : Fin (2*TexOriginalDirectDonorA p h) =>
    texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) w)
  let seek := texOriginalWritebackParkedBLeftTable (a:=2*TexOriginalDirectDonorA p h) home
  let copy := texOriginalCorrectedDonorCopyTable live low high (texOriginalActualAWriteCorrectedDonor hp hh)
  let back := unaryShortTwoRewindTable (fun w=>H.first (donor w)) low
  let author := phaseSpliceTable copy back (1 : Fin 2) (0 : Fin 4)
  let load := phaseSpliceTable seek author (1 : Fin 2) (phaseSpliceOldMode 4 (0 : Fin 2))
  let parent := phaseSpliceTable load (unaryBHeaderExitTable originalLast)
    (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (3 : Fin 4))) (0 : Fin 2)
  let pEnd := phaseSpliceNewMode 8 (1 : Fin 2)
  let arm := texOriginalFirstDirectReadOnlyEnterBc (a:=2*TexOriginalDirectDonorA p h) guide
  let mark := phaseSpliceTable parent arm pEnd (0:Fin 4)
  let aEnd := phaseSpliceNewMode 10 (3:Fin 4)
  let rawHead := texActualPositiveHeaderSixMaterial hb (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
  let head := packedBFieldLiftTable rawHead hbHeader
  let readLast := fun w=>(texChildHeaderPackedWriter hb).last (unitRulerOld hbHeader w)
  let op : Table 3 (2*TexOriginalDirectDonorA p h) (TexOriginalSharedFrameB p b):=texParentFirstDirectAuthor hbHeader
  let headCode:=texOriginalFixedGuidePlaneOldTable hr (phaseSpliceTable head op (5:Fin 6) (0:Fin 3))
  let hdr:=phaseSpliceTable headCode (unaryBHeaderExitTable (fun w=>readLast (stationarySlotOld hr w)))
    (phaseSpliceNewMode 6 (2:Fin 3)) (0:Fin 2)
  let hdrSeed : Fin 11 := phaseSpliceOldMode 2 (phaseSpliceOldMode 3 (phaseSpliceOldMode 4 (0:Fin 2)))
  let T := phaseSpliceTable mark hdr aEnd hdrSeed

  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let depositBody := texOriginalDirectAViewTable view
    (texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hb hm hbHeader)
  let put := fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) =>
    stationarySlotWord (if f then (1 : Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
  let lowA := fun w=>lowDecode (texActualDonorProtectedMaterial hp hh w)
  let copyRecord := texOriginalDirectDepositLeftPlane hr depositBody lowA put
  let rewind := texActualCompletedDepositReturnEightMaterial lowA (texEpochRecordLeftRead hg)
    (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
  let startRewind : Fin 8 := phaseSpliceOldMode 4 (phaseSpliceOldMode 2 (0 : Fin 2))
  let prepare := phaseSpliceTable copyRecord rewind (1 : Fin 2) startRewind
  let reachedC := phaseSpliceNewMode 14 (phaseSpliceNewMode 9 (1:Fin 2))
  let startCopy : Fin 10 := phaseSpliceOldMode 8 (0 : Fin 2)
  phaseSpliceTable T prepare reachedC startCopy

end TwoTapes.Physical.Preparation
