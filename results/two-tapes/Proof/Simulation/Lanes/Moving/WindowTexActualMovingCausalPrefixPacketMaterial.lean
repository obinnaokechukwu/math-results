module
public import WindowTexActualMovingStrictCallerSlicesFromMeasuredReceiptMaterial
public import WindowTexActualRelativeChildTreeEvidenceMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreMovingReturnReachedPrefixFenceWorkMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual moving slot through its strict child and its measured
code2 return body. All phases and source/ordinal clocks belong to the
one chosen physical configuration and same P. The subsequent actual
fit/terminal continuation can be appended to returnPaid; no future
state or second child is represented. -/
structure TexActualMovingCausalPrefixPacketMaterial {q u v A B k g:Nat}{OA C V:Type}
    (S:Table q A B)
    (P:OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g) (TexTwoTapeOriginalWord A B) (Fin g))
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (epochStart price parentRow slots j e K SB:Nat) (Aj W Bc:Int)
    (read:Fin B→Fin k→Fin g) (marked:Fin B→Fin k→Bool)
    (permanentA:Option (TexTwoTapeOriginalWord A B)→OA)
    (preObserver:Fin A→C) (returnObserver:Fin A→V)
    (ownsA ownsB:Int→Prop)
    (x:Configuration q A B) (ctrl:Fin v) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (logical:TexActualVirtualRecordMaterial k g) where
  prePaid:Nat
  childPaid:Nat
  returnPaid:Nat
  child:Configuration q A B
  finish:Configuration q A B
  resumed:Configuration q A B
  out:Configuration q A B
  logicalOut:TexActualVirtualRecordMaterial k g
  tree:ClockTree
  virt:Fin v
  ord:Nat
  co:Nat
  cur:Nat
  lat:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))
  rows:List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))
  semanticRows:List (Fin k→Fin g)
  positive:0<childPaid
  childEq:child=run S x prePaid
  childA:child.headA=Aj
  childB:child.headB=Bc
  resumedEq:resumed=run S finish 2
  outEq:out=run S resumed returnPaid
  preWork:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z ctrl ordinal coin cursor latch
    ∀ t≤prePaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap x)=
      some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)
  strictWork:texUnitOriginalRunWork (originalPaperPreDriver P) source coins childPaid
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
      some (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat,rows)
  callerWork:texUnitOriginalRunWork (originalPaperPreDriver P) source coins 2
    (texActualNonrootPhysicalWrap (u:=u) finish virt ord co cur lat)=
      some (texActualNonrootPhysicalWrap (u:=u) resumed virt ord co cur lat,
        texTwoTapeOriginalQuietReports (run S finish) cur ord 0 2)
  callerCombined:∀ t≤2,texUnitOriginalRunWork (originalPaperPreDriver P) source coins (childPaid+t)
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=
      some (texActualNonrootPhysicalWrap (u:=u) (run S finish t) virt ord co cur lat,
        rows++texTwoTapeOriginalQuietReports (run S finish) cur ord 0 t)
  returnWork:let wrap (z:Configuration q A B):=texActualNonrootPhysicalWrap (u:=u) z virt ord co cur lat
    ∀ t≤returnPaid,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap resumed)=
      some (wrap (run S resumed t),texTwoTapeOriginalQuietReports (run S resumed) cur ord 0 t)
  childExit:TexActualVirtualExitMaterial source (2^e) cursor (Bc+Int.ofNat e) read marked child finish logical logicalOut rows
  strictExit:TexActualVirtualExitMaterial source (2^e) cursor (Bc+Int.ofNat e) read marked child resumed logical logicalOut
    (rows++texTwoTapeOriginalQuietReports (run S finish) cur ord 0 2)
  actual:texActualVirtualRun source (2^e) cursor logical=some (logicalOut,semanticRows)
  curEq:cur=cursor+2^e
  ordEq:ord=ordinal+2^e
  treeEvidence:TexActualRelativeChildTreeEvidenceMaterial P source coins read marked epochStart price e parentRow slots j childPaid tree finish rows
  treeBegin:texActualTreeBegin tree=0
  treeStop:texActualTreeStop tree=childPaid
  treeCert:ClockTree.TexActualExponentCertificate source epochStart price e (parentRow*slots+j) tree
  preVisits:∀ t≤prePaid,ownsA (run S x t).headA∧ownsB (run S x t).headB
  preLower:∀ t≤prePaid,W≤(run S x t).headB
  preProtected:∀ t≤prePaid,∀ z,preObserver ((run S x t).tapeA z)=preObserver (x.tapeA z)
  preExterior:∀ t≤prePaid,∀ z,z<W → (run S x t).tapeB z=x.tapeB z
  strictVisits:∀ t≤childPaid+2,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)
  strictRect:∀ t≤childPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (z,rs) →
      Aj≤z.work.header.heads 0∧z.work.header.heads 0<Aj+Int.ofNat (K*2^e)∧
      Bc≤z.work.header.heads 1∧z.work.header.heads 1<Bc+Int.ofNat (SB*2^e)
  strictExterior:∀ t≤childPaid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t
    (texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch)=some (z,rs) →
      (∀ i,i<Aj∨Aj+Int.ofNat (K*2^e)≤i → z.work.tape (0,i)=(texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch).work.tape (0,i)) ∧
      (∀ i,i<Bc∨Bc+Int.ofNat (SB*2^e)≤i → z.work.tape (1,i)=(texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch).work.tape (1,i)) ∧
      (∀ i,permanentA (z.work.tape (0,i))=permanentA ((texActualNonrootPhysicalWrap (u:=u) child ctrl ordinal coin cursor latch).work.tape (0,i)))
  callerEchoA:resumed.tapeA=finish.tapeA
  callerEchoB:resumed.tapeB=finish.tapeB
  callerHomes:resumed.headA=Aj∧resumed.headB=Bc
  returnVisits:∀ t≤returnPaid,ownsA (run S resumed t).headA∧ownsB (run S resumed t).headB
  returnLower:∀ t≤returnPaid,W≤(run S resumed t).headB
  returnProtected:∀ t≤returnPaid,∀ z,returnObserver ((run S resumed t).tapeA z)=returnObserver (resumed.tapeA z)
  returnExterior:∀ t≤returnPaid,∀ z,z<W → (run S resumed t).tapeB z=resumed.tapeB z

/-- Real code2 return endpoint and all independent physical input
charts for its actual ordinary detector or true last route. The
resumed tape is the same chosen strict child after its two caller
ticks; raw control and actual saved data are retained separately. -/
structure TexActualMovingReturnedPhysicalStageMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1) → Bool)≃Fin h)(E:Fin p≃(Fin k → Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(ordinary:Bool)(Aj W Bc B0 ALo:Int)(m u e j K paid:Nat)
    (center:Fin k → Int)(reverse:Fin k → Bool)(used:Fin k → Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (x resumed out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)):Prop where
  modeRead:out.state=mode
  poseA:out.headA=Aj
  poseB:out.headB=W+Int.ofNat (6*m)
  paidCap:paid≤(2*K+(k+10)+45)*m+4+k*(26*m+2*k+8)+(2*(k+10)+3)*m
  resumeShort:∀ i<m,let w:=unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) (resumed.tapeB (B0+Int.ofNat i))))
    rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)
  resumeRight:∀ z,W≤z → z≤Bc-1 → decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (resumed.tapeB z)=(1:Fin 2))=decide (z=Bc-1)
  resumeArith:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    ∀ i<u,let w:=resumed.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)
  resumeIndex:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    texSlotCounterValue u (fun i=>F.digit (resumed.tapeB (ALo+Int.ofNat i)))=j
  resumeHeader:let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    (∀ i<e,let w:=resumed.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
    (e=0 → H.token (resumed.tapeB Bc)=false)
  resumeSigns:∀ l,texEpochLaneGuideRead D hg (resumed.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l
  resumeLeft:∀ i≤6*m,texEpochRecordLeftRead hg (resumed.tapeB (W+Int.ofNat i))=decide (i=0)
  resumeReserve:∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) →
    texEpochLaneGuideRead D hg (resumed.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))
  resumeSaved:ordinary=true→
    (∀ i≤m+1,texEpochRecordLeftRead hg (resumed.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)) ∧
    ∀ l i,i<m → texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (resumed.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) l=
      (if i<used l then (texEpochIncomingSlotDatum hp E (x.tapeA (Aj+Int.ofNat i)) l).1 else blank,decide (i<used l))
  returnedWindow:∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (reverse l) i
    texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (W+Int.ofNat i))) l=
      (logicalOut.data l z,decide (z=logicalOut.head l))
  zeroCues:∀ l:Fin k,∀ z,W≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m) → texEpochLaneGuideRead D hg (out.tapeB z) l.castSucc=false
  off:∀ z,z<Bc ∧ (z<W∨W+Int.ofNat (6*m)<z) → out.tapeB z=resumed.tapeB z
  rawHeld:∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (resumed.tapeB z))
  headerHeld:∀ z,Bc≤z → texActualMovingHeaderLetterMaterial hd hr hg (out.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (resumed.tapeB z)
  leftHeld:∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (resumed.tapeB z)
  permanentHeld:∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z))=
    consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (resumed.tapeA z))
  exteriorA:∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → out.tapeA z=resumed.tapeA z
  nav:∀ i<K*m,let w:=out.tapeA (Aj+Int.ofNat i)
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp w
    rulerLowBit (unitRulerBits nav)=decide (i=0)∧rulerHighBit (unitRulerBits nav)=decide (i+1=K*m)∧
      texSelectedAllocatorRawOrigin ha0 nav=false∧rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)
  wall:∀ i≤6*m,texEpochLaneGuideRead D hg (out.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)

end TwoTapes.Physical.Preparation
