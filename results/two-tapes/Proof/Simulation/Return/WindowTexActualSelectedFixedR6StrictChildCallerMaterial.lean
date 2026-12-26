module
public import WindowTexActualR6EpochSentinelCallerMaterial
public import WindowTexActualR6StartupSentinelAddressesMaterial
public import WindowTexActualSelectedAllocatorPaintedReadback
public import WindowTexActualSelectedFixedUnitEndpointMaterial
public import WindowTexActualEndpointStrictReceiptNonrootLiteralProgramMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Both distinct actual navigation observations. These read the
same native selected allocator nav word, whose outer two bits
were painted by the actual slot tiling; the separate inner bit
is the unique A1 origin. Neither is the second-short ruler. -/
def texActualSelectedStartupHomeMaterial {a r : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Bool :=
  texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr w)

def texActualSelectedStartupSlotLowMaterial {a r : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (w : Fin (TexSelectedAllocatorFullA r a)) : Bool :=
  rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr w))

/-- Exact painted allocator chart for the selected sentinel
predicates, from the already native real tiling readback. -/
theorem texActualSelectedStartupSentinelChartMaterial {q a b r : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (K m slots : Nat)
    (seed : Configuration 6 (TexSelectedAllocatorFullA r a) b)
    (x : Configuration q (TexSelectedAllocatorFullA r a) b)
    (painted : TexFrameSlotsActualPaintedGuides K m
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr true)
      (texSelectedAllocatorNavPut ha0 hN hw ha hA hr false) seed slots x) :
    ∀ i<slots,∀ t<K*m,
      let w:=x.tapeA (seed.headA+Int.ofNat (i*(K*m)+t))
      texActualSelectedStartupSlotLowMaterial hN hw ha hA hr w=decide (t=0) ∧
      texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hr w=(decide (i=0)&&decide (t=0)) := by
  intro i hi t ht
  have read:=texActualSelectedAllocatorPaintedReadback ha0 hN hw ha hA hr K m slots seed x painted i hi t ht
  exact ⟨read.1,read.2.2.1⟩

/-- The strict child's actual returned record and measured clock
are consumed on the very same fixed selected P: actual original
literal actual startup raw count codec and chosen U/V/E, actual concrete local unit bank,
literal native second-short high, actual allocated slot-low and unique A1 origin, actual R6 core,
actual epoch root selector, actual selected startup sentinel
producer/live/done, common literal saved-code decoder.
No ret/peek equation, future returned child, or full parent trace
is assumed. The smaller-exponent IH is applied exactly once at
the genuinely reached child I1, and its chosen same-run witness
is passed through the native two-paid caller seam. The actual
finite direct/suffix/epoch bank factories remain explicit inputs. -/
theorem texActualSelectedFixedR6StrictChildCallerMaterial
    {q a rA p b h k g opening closing : Nat}{OA : Type}
    (W : TexActualR6CoreWidthsMaterial)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hrA : 0<rA) (b0 : 0<2*b)
    (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b))
    (hB : 0<TexFixedArithRaw b) (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))(hg : 0<h)
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (enc : Fin p≃(Fin k→Fin g×Bool))
    (old : Table q (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (full : Table W.startupModes (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (allocatorStop : Fin W.startupModes)
    (H : Table 3 (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (B : Table (2+(4*(W.blocks+2)+16)+3) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W)→Fin (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))→
      Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→
      Instruction (q+texActualR6CoreExtraMaterial W) (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
        (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (T : TexActualEpochGlobalPhaseTablesMaterial (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)) opening closing)
    (rootEntry : Fin (q+texActualR6CoreExtraMaterial W))
    (blank : Fin g) (blankWord : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (permanentA : Option (TexTwoTapeOriginalWord (2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
      (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))→OA)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price parentS exponent parentRow arityChild j K SB : Nat) (strict : exponent<parentS)
    (Aj Bc : Int) (saved : Fin 4) (nonroot : saved≠0)
    (ownsA ownsB writesA writesB : Int→Prop) :
    let E:=texActualEpochGlobalExtraMaterial opening closing
    let A:=2*TexPreparedChildA rA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hrA
    let low:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hrA
    let high:=fun w : Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hrA (stationarySlotOld (by decide : 0<2) w)))
    let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
    let Q:=q+texActualR6CoreExtraMaterial W+E+1
    let oldA:=texActualParkedASeekMaterial (b:=D) (fun w : Fin A=>home (stationarySlotOld (by decide : 0<2) w)) .reverse
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hrA hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp
      (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let marked:=fun w l=>V.marked (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let first:=fun w=>U.first (U.keepB w)
    let last:=fun w=>U.last (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let stationaryB:=texActualSelectedStationaryEndpointObserveMaterial (a:=A) hp b0 hc hb hB hd hh hr hg
    let recordLeft:=texEpochRecordLeftRead hg
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let peek:=lift (texActualR6PeekModeMaterial q W)
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let entry:=lift (texActualR6PreparedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h)
      (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let resumeFor:=fun c=>lift (texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
      (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
      (texActualR6RejectModeMaterial q W) c)
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home low
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    (∀ sz row,sz<parentS→∀ (Aj Bc:Int)(child:Configuration Q A D)(logical:TexActualVirtualRecordMaterial k g)
      (ctrl:Fin 1)(ordinal coin cursor:Nat)(latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
      TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart row sz K SB
        Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB→
      TexActualRecursiveI4EndpointReceiptMaterial P source coins returned read marked token first last permanentA stationaryB recordLeft
        epochStart price row sz K SB Aj Bc child logical ctrl ordinal coin cursor latch ownsA ownsB) →
    ∀ (child : Configuration Q A D) (logical : TexActualVirtualRecordMaterial k g)
      (ctrl : Fin 1) (ordinal coin cursor : Nat)
      (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))),
    ownsB (Bc-1) →
    code (child.tapeB (Bc-1))=saved →
    TexActualRecursiveFrameInputMaterial zero entry high token first last U V source epochStart (parentRow*arityChild+j) exponent K SB
      Aj Bc child logical ordinal cursor ownsA ownsB writesA writesB →
    let start:=texActualNonrootPhysicalWrap (u:=10*D^5+1) child ctrl ordinal coin cursor latch
    ∃ (paid : Nat)(finish : Configuration Q A D)(virt : Fin 1)(ord co cur : Nat)
      (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
      (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
      (out : TexActualVirtualRecordMaterial k g)(tree : ClockTree),
      let R:=run S finish
      let W (x : Configuration Q A D):=texActualNonrootPhysicalWrap (u:=10*D^5+1) x virt ord co cur lat
      0<paid ∧ finish.state=returned ∧ finish.headA=Aj ∧ finish.headB=Bc ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins paid start=some (W finish,rows) ∧
      finish.tapeB (Bc-1)=child.tapeB (Bc-1) ∧
      R 1=⟨peek,finish.tapeA,finish.tapeB,Aj,Bc-1⟩ ∧
      R 2=⟨resumeFor saved,finish.tapeA,finish.tapeB,Aj,Bc⟩ ∧
      code ((R 1).tapeB (R 1).headB)=saved ∧
      (∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (paid+t) start=
        some (W (R t),rows++texTwoTapeOriginalQuietReports R cur ord 0 t)) ∧
      (∀ t≤paid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs)→
        ownsA (z.work.header.heads 0) ∧ ownsB (z.work.header.heads 1)) ∧
      TexActualVirtualExitMaterial source (2^exponent) cursor (Bc+Int.ofNat exponent) read marked
        child (R 2) logical out (rows++texTwoTapeOriginalQuietReports R cur ord 0 2) ∧
      cur=cursor+2^exponent ∧ ord=ordinal+2^exponent ∧
      TexActualRelativeChildEvidenceMaterial P source coins read marked epochStart price exponent
        parentRow arityChild j paid finish rows ∧
      texActualTreeBegin tree=0 ∧ texActualTreeStop tree=paid ∧
      ClockTree.TexActualExponentCertificate source epochStart price exponent (parentRow*arityChild+j) tree ∧
      (∀ i≤4*2^exponent,stationaryB ((W (R 2)).work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))=
        stationaryB (start.work.tape (1,Bc+Int.ofNat exponent+Int.ofNat i))) ∧
      (0<exponent→∀ i≤4*2^exponent,recordLeft ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=decide (i=0)) ∧
      (exponent=0→∀ i≤4*2^exponent,recordLeft ((R 2).tapeB (Bc+Int.ofNat exponent+Int.ofNat i))=
        recordLeft (child.tapeB (Bc+Int.ofNat exponent+Int.ofNat i))) := by
  intro E A home low high D Q oldA gr raw base U V read marked token first last put stationaryB recordLeft unit launch core lift returned peek zero entry
    code resumeFor prod live done S P smaller child logical ctrl ordinal coin cursor latch ownCode authored input start
  have rows:=texActualR6EpochSentinelNonrootRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix
    repaintStart movingEntry token T rootEntry 0 0 (by decide) (by decide)
    (texActualR6StartupSentinelProducerLocalMaterial W allocatorStop)
    (texActualR6StartupSentinelHomeLocalMaterial W 0) done home low
  have chosen:=smaller exponent (parentRow*arityChild+j) strict Aj Bc child logical ctrl ordinal coin cursor latch input
  have childHeadB : child.headB=Bc := input.2.1.poseB
  have sourceCursor : cursor=epochStart+(parentRow*arityChild+j)*2^exponent := input.2.2.2.2.1
  exact texActualEndpointStrictReceiptNonrootOnLiteralProgramMaterial S zero returned peek rows.1 rows.2.1
    code resumeFor saved nonroot rows.2.2.1 rows.2.2.2 launch high unit source coins read marked token first last
    permanentA stationaryB recordLeft epochStart price exponent parentRow arityChild j K SB Aj Bc child logical
    ctrl ordinal coin cursor latch ownsA ownsB ownCode childHeadB sourceCursor authored chosen

end TwoTapes.Physical.Preparation
