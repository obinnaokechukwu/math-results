module
public import WindowTexActualLateDirectIngressCodeThreeMaterial
public import WindowTexActualLatePositiveHeaderEightMaterial
public import WindowTexActualPreparedDepositReturnTenMaterial
public import WindowTexActualZeroSixBankDefinitionMaterial
public import WindowTexActualParentDonorExitProtectedVisitsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current fixed late positive32 body, extracted from the
measured selected positive source telescope without any runtime
configuration or inputs. Code3 is produced before the actual
header8 and deposit-return10 on the same physical fields. -/
def texActualLateDirectPositiveThirtyTwoBankMaterial {p h b r : Nat}
    (hp : 0<p) (hh : 0<h) (hb : 0<2*(p*(UnitRulerB b)))
    (hm : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hbHeader : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (home live low high originalLast guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowDecode : (Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h)→Bool) :
    Table 32 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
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
  let arm := phaseSpliceTable (texOriginalRetainedSeekParentRight guide)
    (texOriginalLateDirectIngressAuthor hbHeader hr) (1 : Fin 2) (0 : Fin 2)
  let mark := phaseSpliceTable parent arm pEnd (phaseSpliceOldMode 2 (0 : Fin 2))
  let aEnd := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (1 : Fin 2))
  let hdr := texActualLatePositiveHeaderEightTableMaterial hb hbHeader hr (fun w=>H.first (donor w)) (fun w=>H.last (donor w))
  let hdrSeed : Fin 8 := phaseSpliceOldMode 2 (phaseSpliceOldMode 4 (0 : Fin 2))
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
  let reachedC := phaseSpliceNewMode 14 (7:Fin 8)
  let startCopy : Fin 10 := phaseSpliceOldMode 8 (0 : Fin 2)
  let finalTable := phaseSpliceTable T prepare reachedC startCopy
  finalTable

/-- Literal current fixed late zero10 body, physical code3 before
the genuine current six-mode zero preparation. -/
def texActualLateDirectZeroTenBankMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let gr := texEpochRecordGuidePos hg
  let seek := texOriginalRetainedSeekParentRight (a:=2*TexOriginalDirectDonorA p h) guide
  let advance := texOriginalLateDirectIngressAuthor (a:=2*TexOriginalDirectDonorA p h) hr gr
  let T := phaseSpliceTable seek advance (1:Fin 2) (0:Fin 2)
  let prep := texActualZeroSixBankMaterial hp hd hh hr hg slotLow
  phaseSpliceTable T prep (phaseSpliceNewMode 2 (1:Fin 2))
    (phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (0:Fin 2)))

end TwoTapes.Physical.Preparation
