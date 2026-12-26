module
public import WindowTexActualRootSelectedPositiveHomeReadyMaterial
public import WindowTexActualRootSelectedUnaryHeaderGrowthMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

structure TexActualRootPositiveOpeningStaticBankMaterial (a b : Nat) where
  count : Nat
  table : Table count a b
  entry : Fin count
  stop : Fin count

/-- Exact literal fixed positive home-ready bank, independent of
the actual epoch length and future center values. The entry and
terminal addresses are the genuine nested finite splice modes. -/
def texActualRootSelectedPositiveHomeReadyBankMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    : TexActualRootPositiveOpeningStaticBankMaterial
      (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let U:=texActualRootSelectedOriginMarkedFreshPrefixTableMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EG D
  let low:=fun w=>rulerLowBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let high:=fun w=>rulerHighBit (unitRulerBits (texActualRootEpochMasterBReadMaterial h0 hc hb hp hB hd hr hg w))
  let lanes:=(List.finRange k).filter (fun j=>decide (j≠last))
  let banks:=texActualRootSelectedLaneNonfinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high
  let F:=texActualRootLaneFoldBankMaterial banks lanes
  let V:=texActualRootSelectedLaneFinalBankMaterial ha0 hN hw ha hA hp hd hh hr hg EP EG D E low high last
  let L:=phaseSpliceTable F.table V F.stop 0
  let launch:=phaseSpliceOldMode 11 (texActualRootLaneFoldLaunchMaterial banks lanes)
  let Old:=phaseSpliceTable U L 91 launch
  let gate:=phaseSpliceNewMode 92 (phaseSpliceNewMode F.count (10:Fin 11))
  let Author:=texActualEpochRootRecordEndReverseTableMaterial
    (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides)) hp hd hh hr hg
  let Before:=phaseSpliceTable Old Author gate 0
  let Home:=texActualRootScratchOriginHomeConsumeTableMaterial (a:=TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
    (b:=TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base))
  let beforeStop:=phaseSpliceNewMode (92+(F.count+11)) (2:Fin 3)
  let T:=phaseSpliceTable Before Home beforeStop 0
  let start:=phaseSpliceOldMode 4 (phaseSpliceOldMode 3 (phaseSpliceOldMode (F.count+11)
    (phaseSpliceOldMode 38 (phaseSpliceOldMode 40 (phaseSpliceOldMode 10 (phaseSpliceOldMode 2 (0:Fin 2)))))))
  ⟨((92+(F.count+11))+3)+4,T,start,phaseSpliceNewMode ((92+(F.count+11))+3) (3:Fin 4)⟩

/-- Actual eight-bank ABI positiveOpen, with the true one-cell
exponent author at its beginning, then the verified home-ready
loader. Existing growRuler12 stays unchanged, existing growHeader4
is the separately measured B-header seek, and author3 stays real. -/
def texActualRootSelectedEpochPositiveOpenBankMaterial {perm guides base p h k g : Nat}
    (ha0 : 0<(TexActualEpochBaseAMaterial perm guides)) (hN : 0<ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)) (hw : 0<UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides)))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB (TexActualEpochBaseAMaterial perm guides))))) (hp : 0<p)
    (h0 : 0<2*UnitRulerB base) (hc : 0<TexFixedArithBase (UnitRulerB base))
    (hb : 0<ConsumedPackedB (TexFixedArithBase (UnitRulerB base)))
    (hB : 0<TexFixedArithRaw (UnitRulerB base))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base))))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw (UnitRulerB base)))))) (hg : 0<h)
    (EP : Fin perm≃(Fin k→Fin g×Bool)) (EG : Fin guides≃(Fin k→Bool))
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (last : Fin k)
    : TexActualRootPositiveOpeningStaticBankMaterial
      (2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
      (TexEpochRecordGuideSize h*TexFixedArithFullB p (UnitRulerB base)) :=
  let H:=texActualRootSelectedPositiveHomeReadyBankMaterial ha0 hN hw ha hA hp h0 hc hb hB hd hh hr hg EP EG D E last
  let Header:=texActualRootUnaryHeaderGrowthTableMaterial (a:=2*TexSelectedAllocatorFullA p (TexActualEpochBaseAMaterial perm guides))
    (texActualRootSelectedHeaderWriterMaterial hd hr hg)
  ⟨5+H.count,phaseSpliceTable Header H.table 4 H.entry,phaseSpliceOldMode H.count (0:Fin 5),phaseSpliceNewMode 5 H.stop⟩

end TwoTapes.Physical.Preparation
