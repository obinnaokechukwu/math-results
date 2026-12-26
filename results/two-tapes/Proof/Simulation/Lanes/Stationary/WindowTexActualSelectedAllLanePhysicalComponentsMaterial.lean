module
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
public import WindowTexActualR6FirstOrderPrefixMaterial
public import WindowTexActualSelectedFirstReflect36Material
public import WindowTexActualSelectedBroadcast10Material
public import WindowTexActualSelectedBroadcastMirrorChartAndClockMaterial
public import WindowTexActualSelectedFirstOptionalMirrorCleanupMaterial
public import WindowTexActualSelectedFirstCleanupRewindMaterial
public import WindowTexActualFirstSignUniformTableMaterial
public import WindowTexActualMirrorToStationaryHighAuthorMaterial
public import WindowTexActualSelectedEnlargedAdvanceA2Material
public import WindowTexActualSelectedIncoming24TableMaterial
public import WindowTexActualSelectedClearStationaryAndReturnA1Material
public import WindowTexActualSelectedTrailingAndInitialWindowMaterial
public import WindowTexActualEpochMirrorToStationaryLeft
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every logical lane's actual original selected comparator, with
fresh same physical short A ruler and genuine returned-data reader.
The first lane is exactly the earlier physical order table; no tape
data or ghost arity enters the static factory. -/
def texActualSelectedAllLaneOrderMaterial {p a b k g r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (hp : 0<p) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) :
    Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
  let returned:=fun w=>(E (texActualFirstReturnBDataMaterial hp hd hh hr (texEpochRecordGuidePos hg) w) lane).2
  texActualFirstChildOrderTemplateTableMaterial (texActualFirstChildTemplateLensMaterial hp ha hA E lane) enter returned

/-- Literal current physical components for each of the fixed k
lanes and either signed branch, with last-lane cleanup determined
only by the finite lane index. All physical field readers are
native exact selected ones. The later read-only back8 is separate. -/
def texActualSelectedAllLaneComponentsMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative : Bool) :
    TexActualR6LaneSuffixComponentsMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
  let lo := fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
  let hi := fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
  let high := fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let prefB:=texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane
  let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
  let recordEnd := fun w : Fin (TexFixedArithFullB p b) =>
    decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w)))=(1:Fin 2))
  let sign : Table (6+(8+(k+2))+3) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b) :=
    cast (congrArg (fun n=>Table n (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
      (show 19+k=6+(8+(k+2))+3 by omega)) (texActualFirstSignUniformTableMaterial G hg negative lo hi lane)
  {reach:=texActualFirstOrderReachMirrorTableMaterial G hg lo
   reflect:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
   broadcast:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
   cleanup:=texActualSelectedFirstOptionalMirrorCleanupTableMaterial G hg (decide (lane.val+1=k))
   rewind:=signedRulerDriveTable (texActualRetainedOriginReadMaterial h0 hN hw ha hA hp) .left .stay false
   sign:=sign
   advance:=texActualAdvanceFirstSlotTableMaterial high
   toStationary:=texActualMirrorToStationaryHighAuthorTableMaterial G hg recordEnd
   incoming:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler negative
   clear:=texActualSelectedClearStationaryAndReturnA1TableMaterial h0 hN hw ha hA hp G hg lane
   stage:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative}

end TwoTapes.Physical.Preparation
