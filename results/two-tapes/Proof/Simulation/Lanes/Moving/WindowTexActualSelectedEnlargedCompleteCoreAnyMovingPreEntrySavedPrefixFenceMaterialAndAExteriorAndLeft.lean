module
public import WindowTexActualSelectedMovingIncomingAnySlotNarrowAExteriorMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreSaverPrefixAWorkMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreIncomingPrefixAWorkMaterial
public import WindowTexActualSelectedMovingSaverIncomingBLowerMaterial
public import WindowTexActualReversePhysicalBVisitMaterial
public import WindowTexActualQuietPhysicalWorkConcatMaterial
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualR6EpochSentinelCueOnlySaverMeasuredWorkMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual ordinary saver or genuine last bypass, followed by the actual all-lane moving incoming bank, in the complete fixed selected P. Exact physical staging, sibling header and right guide, actual quiet Work/visits and no additional child execution. -/
theorem texActualSelectedEnlargedCompleteCoreAnyMovingPreEntrySavedPrefixFenceMaterialAndAExteriorAndLeft {q a b p h g k K opening closing:Nat}
    (hg:0<h) (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs:0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner:0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (D:(Fin (k+1)→Bool)≃Fin h) (enc:Fin p≃(Fin k→Fin g×Bool)) (hk:0<k)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins:CoinTable)
    (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (s jSlot:Nat) (positive:0<s) (Kroom:8≤K) (liveSlot:jSlot<2^texShortScale s) (A1 Bp:Int)
    (logical:TexActualVirtualRecordMaterial k g) (head:Fin k→Nat) (center:Fin k→Int) (sign:Fin k→Bool) (used:Fin k→Nat)
    (ordinary:Bool) (ownsA ownsB writesA writesB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let W:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial W+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial W)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial W) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial W)) (blank:Fin g) (blankWord:Fin BSize)
      (x:Configuration Q A BSize),
    let allocatorStop:=texActualR6EnlargedSelectedStartupStopMaterial blocks K k (texOriginalActualMovingFullReturnCount K k+20)
      (texActualDetectorAllFitCount k) (texOriginalActualAllSuccessfulShiftCount k) (112+(k+116)*(k-1+1)) allLanes ingress
    let home:=texActualSelectedStartupHomeMaterial ha0 hN hw ha hA hp
    let rootLow:=texActualSelectedStartupSlotLowMaterial hN hw ha hA hp
    let workHigh:=fun w:Fin A=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide:0<2) w)))
    let gr:=texEpochRecordGuidePos hg
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let base:=texPreparedBankCountCodec hA hp hB hp hd hr raw
    let U:=texActualOuterASelectedCountCodecMaterial (texOriginalActualOuterGuideCountCodec base hg)
    let V:=texNestedChildRecordView hp (⟨fun d l=>(enc d l).1,fun d l=>(enc d l).2⟩ : TexStationaryRecordView p k g)
    let read:=fun w l=>V.symbol (U.keepB w) l
    let token:=fun w=>U.token (U.keepB w)
    let put:=texActualSharedUnitPutMaterial hp hd hh hr gr enc
    let unit:=texActualEpochFixedUnitBankMaterial (a:=A) blank read put
    let launch:=texActualEpochFixedUnitLaunchMaterial blankWord
    let core:=texActualSelectedEnlargedCompleteCueCoreMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk blank old baseRest
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial W) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q W)
    let returned:=lift (texActualR6ReturnedModeMaterial q W)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing W allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing W 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q W)
      rootEntry (texActualR6ZeroModeMaterial q W) prod live done home rootLow
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins

    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let A2:=A1+Int.ofNat (jSlot*(K*m))
    let W0:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let H:=W0+Int.ofNat (6*m)
    let Bc:=W0+Int.ofNat ((blocks+2)*m)
    let saved:=W0+Int.ofNat (7*m+1)
    let Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    x.state=lift (if ordinary then texActualR6MovingSaverModeMaterial q W else texActualR6MovingIncomingModeMaterial q W) →
    x.headA=A2 → x.headB=H →
    (∀ l,used l≤m) →
    (∀ l,2*m≤head l∧head l≤4*m) →
    (∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=logical.head l) →
    (ordinary=true → ∀ l:Fin k,∀ i<m,(texEpochIncomingSlotDatum hp enc (x.tapeA (A2+Int.ofNat i)) l).2=decide (i<used l)) →
    (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr enc
      (stationarySlotOld gr (x.tapeB (W0+Int.ofNat i))) l=
      (logical.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=logical.head l))) →
    (∀ l,texEpochLaneGuideRead D hg (x.tapeB (W0+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) →
    (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (x.tapeA (A2+Int.ofNat i));
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) →
    (∀ i≤4*m,rulerLowBit (unitRulerBits (nav (x.tapeA (A2+Int.ofNat i))))=decide (i=0)) →
    (∀ i≤4*m,texEpochSlotOneWindowCap (x.tapeA (A2+Int.ofNat i))=decide (i=4*m)) →
    (∀ i≤6*m,texEpochRecordLeftRead hg (x.tapeB (W0+Int.ofNat i))=decide (i=0)) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (x.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ z,H≤z → z≤W0+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (x.tapeB z) (Fin.last k)=decide (z=H)) →
    (∀ l:Fin k,∀ z,H<z → z≤Bc-2 → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=false) →
    (∀ z,H≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    ((∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e)) ∧
      (e=0 → Hdr.token (x.tapeB Bc)=false)) →
    (ordinary=true→∀ i≤m+1,texEpochRecordLeftRead hg (x.tapeB (H+Int.ofNat i))=false) →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((blocks+15)*L) → ownsB z∧writesB z) →
    ∃ savePaid incomingPaid:Nat,
      let mid:=run S x savePaid
      let out:=run S mid incomingPaid
      let paid:=savePaid+incomingPaid
      savePaid=(if ordinary then k*(6*m+3) else 0) ∧ incomingPaid≤k*(44*m+2*k+10) ∧
      out.state=lift (texActualR6MovingChildEntryModeMaterial q W) ∧
      out.headA=A2 ∧ out.headB=H ∧
      (∀ j i,i≤4*m → texEpochIncomingSlotDatum hp enc (out.tapeA (A2+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
      (∀ i≤4*m,rulerLowBit (unitRulerBits (nav (out.tapeA (A2+Int.ofNat i))))=decide (i=0)) ∧
      (∀ i≤4*m,texEpochSlotOneWindowCap (out.tapeA (A2+Int.ofNat i))=decide (i=4*m)) ∧
      (∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (out.tapeA (A2+Int.ofNat i));
        rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
      (∀ z,texEpochIncomingSlotProtected hp (out.tapeA z)=texEpochIncomingSlotProtected hp (x.tapeA z)) ∧
      (∀ z,H≤z → z≤Bc-1 → guide (out.tapeB z)=decide (z=Bc-1)) ∧
      ((∀ i<e,let w:=out.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e)) ∧
        (e=0 → Hdr.token (out.tapeB Bc)=false)) ∧
      (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
      (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
      (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr enc
        (stationarySlotOld gr (out.tapeB (W0+Int.ofNat i))) l=
        (logical.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
         decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=logical.head l))) ∧
      (∀ l:Fin k,∀ z,W0≤z → z≤Bc-2 →
        texEpochLaneGuideRead D hg (out.tapeB z) l.castSucc=
          decide (z=W0+Int.ofNat (if sign l then head l+2*m else head l-2*m))) ∧
      (∀ l,texEpochLaneGuideRead D hg (out.tapeB (W0+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) ∧
      (∀ i≤6*m,texEpochLaneGuideRead D hg (out.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
      (∀ i≤6*m,texEpochRecordLeftRead hg (out.tapeB (W0+Int.ofNat i))=decide (i=0)) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (out.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (x.tapeB z))) ∧
      (∀ z,z<W0 → out.tapeB z=x.tapeB z) ∧
      (∀ z,W0+Int.ofNat (8*m)<z → out.tapeB z=x.tapeB z) ∧
      (ordinary=true→
        (∀ i≤m+1,texEpochRecordLeftRead hg (out.tapeB (H+Int.ofNat i))=decide (i=m+1)) ∧
        ∀ l i,i<m→texActualDetectorRawBLaneWord hp hd hh hr enc (stationarySlotOld gr (out.tapeB (saved+Int.ofNat i))) l=
          (if i<used l then (texEpochIncomingSlotDatum hp enc (x.tapeA (A2+Int.ofNat i)) l).1 else blank,decide (i<used l))) ∧
      (∀ t≤paid, W0≤(run S x t).headB) ∧
      (∀ t≤paid,∀ z,texEpochIncomingSlotProtected hp ((run S x t).tapeA z)=texEpochIncomingSlotProtected hp (x.tapeA z)) ∧
      (∀ t≤paid,∀ z,z<W0 → (run S x t).tapeB z=x.tapeB z) ∧
      (∀ z,H≤z → z≤W0+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=decide (z=H)) ∧
      (∀ z,z<A2∨A2+Int.ofNat (4*m)<z → out.tapeA z=x.tapeA z) ∧
      (∀ z,z≠saved→texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) ∧
      (ordinary=false→∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) :=by
  intro blocks allLanes ingress W A BSize Q old baseRest T rootEntry blank blankWord x allocatorStop home rootLow workHigh gr raw base U V
    read token put unit launch core lift zero returned code prod live done S P wrap Work
    L e m A2 W0 H Bc saved Hdr guide nav mode atA atB usedFit headRoom headValue marks wordChart signs short slot cap left wall reserved outside right digits savedClean aRect bRect
  have grants:=texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have mp:0<m:=grants.1
  have aLease:=texActualMovingSlotRectGrantMaterial s K jSlot Kroom liveSlot A1 ownsA writesA aRect
  have saveCap:W0+Int.ofNat (8*m)≤Bc-1:=grants.2.2.2.2.2
  have saveThrough :
      ∃ savePaid:Nat,
        let mid:=run S x savePaid
        savePaid=(if ordinary then k*(6*m+3) else 0) ∧
        mid.state=lift (texActualR6MovingIncomingModeMaterial q W) ∧ mid.headA=A2 ∧ mid.headB=H ∧ mid.tapeA=x.tapeA ∧
        (∀ z,(∀ i<m,z≠saved+Int.ofNat i) → mid.tapeB z=x.tapeB z) ∧
        (∀ z,∀ j,texEpochLaneGuideRead D hg (mid.tapeB z) j=texEpochLaneGuideRead D hg (x.tapeB z) j) ∧
        (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (mid.tapeB z))=
          texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (x.tapeB z))) ∧
        (∀ t≤savePaid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
        (∀ t≤savePaid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
        (ordinary=true→texEpochRecordLeftRead hg (mid.tapeB saved)=true ∧
          ∀ l i,i<m→texActualDetectorRawBLaneWord hp hd hh hr enc (stationarySlotOld gr (mid.tapeB (saved+Int.ofNat i))) l=
            (if i<used l then (texEpochIncomingSlotDatum hp enc (x.tapeA (A2+Int.ofNat i)) l).1 else blank,decide (i<used l))) ∧
        (∀ z,z≠saved→texEpochRecordLeftRead hg (mid.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) ∧
        (∀ t≤savePaid,W0≤(run S x t).headB) ∧
        (∀ t≤savePaid,(run S x t).tapeA=x.tapeA) :=by
    cases ho:ordinary with
    | false =>
      have startMode: x.state=lift (texActualR6MovingIncomingModeMaterial q W):=by simpa [ho] using mode
      refine ⟨0,rfl,startMode,atA,atB,rfl,fun z _=>rfl,fun _ _=>rfl,fun _=>rfl,?_,?_,?_,?_,?_,?_⟩
      · intro t ht
        have h:t=0:=by omega
        subst t
        rfl
      · intro t ht
        have h:t=0:=by omega
        subst t
        have a:ownsA A2:=by
          have h:ownsA (A2+Int.ofNat 0):=(aLease 0 (Nat.zero_le _)).1
          change ownsA (A2+(0:Int)) at h
          rw [Int.add_zero] at h
          exact h
        have b:ownsB H:=(grants.2.2.2.1 _ (by dsimp only [H]; exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) (by
          have h: H≤W0+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
          exact h.trans saveCap)).1
        change ownsA x.headA∧ownsB x.headB
        rw [atA,atB]
        exact ⟨a,b⟩
      · intro bad
        simp at bad
      · intro z _
        rfl
      · intro t ht
        have h:t=0:=by omega
        subst t
        change W0≤x.headB
        rw [atB]
        exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
      · intro t ht
        have h:t=0:=by omega
        subst t
        rfl
    | true =>
      have measured:=texActualSelectedMovingSaverAnySlotAtReachedBLowerMaterial hk hp hN hw ha hA h0 hc hb hB hd hh hr hg D enc blank
        x s K jSlot positive Kroom liveSlot A1 Bp used ownsA ownsB writesA writesB atA atB usedFit short (marks ho) reserved aRect bRect
      let saverPaid:=texActualLaneClockMaterial (fun _ : Fin k=>(3*m+2)+m+(2*m+1)) k
      have startMode:x.state=lift (texActualR6MovingSaverModeMaterial q W):=by simpa [ho] using mode
      have mountedSave:=texActualSelectedEnlargedCompleteCoreSaverPrefixAWorkMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk
        source coins ordinal coin cursor latch ownsA (fun z=>ownsB z∧W0≤z) old baseRest T rootEntry blank blankWord x saverPaid startMode
        measured.1 measured.2.1 (fun t ht=>⟨(measured.2.2.2.2.2.2.2.2.2.2.2.1 t ht).1,
          (measured.2.2.2.2.2.2.2.2.2.2.2.1 t ht).2,measured.2.2.2.2.2.2.2.2.2.2.2.2.2 t ht⟩)
      have a:=mountedSave.2.2.2.1.trans measured.2.2.1
      have b:=mountedSave.2.2.2.2.1.trans measured.2.2.2.1
      have heldA:=mountedSave.2.1.trans measured.2.2.2.2.1
      have heldB:=mountedSave.2.2.1
      refine ⟨saverPaid,?_,mountedSave.1,a,b,heldA,?_,?_,?_,mountedSave.2.2.2.2.2.1,
        fun t ht=>⟨(mountedSave.2.2.2.2.2.2.1 t ht).1,(mountedSave.2.2.2.2.2.2.1 t ht).2.1⟩,?_,?_,
        fun t ht=>(mountedSave.2.2.2.2.2.2.1 t ht).2.2,mountedSave.2.2.2.2.2.2.2⟩
      · simpa only [ho,ite_true] using measured.2.2.2.2.2.2.2.2.2.2.2.2.1
      · intro z off
        rw [heldB]
        exact measured.2.2.2.2.2.2.2.2.2.1 z off
      · intro z j
        rw [heldB]
        exact measured.2.2.2.2.2.2.2.1 z j
      · intro z
        rw [heldB]
        exact measured.2.2.2.2.2.2.2.2.2.2.1 z
      · intro _
        rw [heldB]
        exact ⟨measured.2.2.2.2.2.1,measured.2.2.2.2.2.2.1⟩
      · intro z hz
        rw [heldB]
        exact measured.2.2.2.2.2.2.2.2.1 z hz
  obtain ⟨savePaid,saveBill,midMode,midA,midB,saveA,saveExterior,saveGuide,saveRaw,saveWork,saveVisits,savedData,savedOtherLeft,saveLower,savePrefixA⟩:=saveThrough
  let mid:=run S x savePaid
  have leftOff (z:Int)(hz:z≤H):∀ i<m,z≠saved+Int.ofNat i:=by
    intro i hi
    have h: H<saved+Int.ofNat i:=by
      dsimp only [H,saved]
      have mZ:0<Int.ofNat m:=Int.ofNat_lt.mpr mp
      have iZ:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at mZ iZ ⊢
      omega
    exact ne_of_lt (hz.trans_lt h)
  have rightOff (z:Int)(hz:W0+Int.ofNat (8*m)<z):∀ i<m,z≠saved+Int.ofNat i:=by
    intro i hi
    have h:saved+Int.ofNat i≤W0+Int.ofNat (8*m):=by
      dsimp only [saved]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
      omega
    exact ne_of_gt (h.trans_lt hz)
  have words (l:Fin k)(i:Nat)(hi:i≤6*m):texActualDetectorRawBLaneWord hp hd hh hr enc
      (stationarySlotOld gr (mid.tapeB (W0+Int.ofNat i))) l=
      (logical.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=logical.head l)):=
    (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr enc (stationarySlotOld gr w) l)
      (saveExterior _ (leftOff _ (Int.add_le_add_left (Int.ofNat_le.mpr hi) _)))).trans (wordChart l i hi)
  have signsMid (l:Fin k):texEpochLaneGuideRead D hg (mid.tapeB (W0+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l:=
    (saveGuide _ _).trans (signs l)
  have shortMid:∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (mid.tapeA (A2+Int.ofNat i));
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m):=by rw [saveA]; exact short
  have slotMid:∀ i≤4*m,rulerLowBit (unitRulerBits (nav (mid.tapeA (A2+Int.ofNat i))))=decide (i=0):=by rw [saveA]; exact slot
  have capMid:∀ i≤4*m,texEpochSlotOneWindowCap (mid.tapeA (A2+Int.ofNat i))=decide (i=4*m):=by rw [saveA]; exact cap
  have leftMid (i:Nat)(hi:i≤6*m):texEpochRecordLeftRead hg (mid.tapeB (W0+Int.ofNat i))=decide (i=0):=by
    have same:mid.tapeB (W0+Int.ofNat i)=x.tapeB (W0+Int.ofNat i):=
      saveExterior (W0+Int.ofNat i) (leftOff _ (Int.add_le_add_left (Int.ofNat_le.mpr hi) _))
    exact (congrArg (texEpochRecordLeftRead hg) same).trans (left i hi)
  have wallMid (i:Nat)(hi:i≤6*m):texEpochLaneGuideRead D hg (mid.tapeB (W0+Int.ofNat i)) (Fin.last k)=decide (i=6*m):=
    (saveGuide _ _).trans (wall i hi)
  have outsideMid (l:Fin k)(z:Int)(lo:H<z)(hi:z≤Bc-2):texEpochLaneGuideRead D hg (mid.tapeB z) l.castSucc=false:=
    (saveGuide _ _).trans (outside l z lo hi)
  have incoming:=texActualSelectedMovingIncomingAnySlotAtReachedBLowerMaterial hk hp hN hw ha hA hd hh hr hg D enc mid s K jSlot positive Kroom liveSlot A1 Bp head center sign logical
    ownsA ownsB writesA writesB midA midB headRoom headValue words signsMid shortMid slotMid capMid leftMid wallMid outsideMid aRect bRect
  let localLaunch:Fin (texActualMovingIncomingUniformCountMaterial k):=⟨0,by unfold texActualMovingIncomingUniformCountMaterial; exact (by decide:0<75).trans_le (Nat.le_add_left 75 _)⟩
  let seed:=texActualFixedLanePrefixSeedMaterial (phaseSpliceView localLaunch mid) (k-1)
  let incomingPaid:=texActualLaneClockMaterial (fun j:Fin k=>texActualMovingIncomingLaneCostMaterial W0 m (head j) j.val (sign j)) k
  have seedFields:=texActualMovingLaneSeedFieldsMaterial (phaseSpliceView localLaunch mid) (k-1)
  have inMount:=texActualSelectedEnlargedCompleteCoreIncomingPrefixAWorkMaterial (K:=K) hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk
    source coins ordinal coin cursor latch ownsA (fun z=>ownsB z∧W0≤z) old baseRest T rootEntry blank blankWord mid seed incomingPaid
    seedFields.1 seedFields.2.1 seedFields.2.2.1 seedFields.2.2.2.1 seedFields.2.2.2.2 midMode incoming.2.2.2.2.1 incoming.2.2.2.1 (fun t ht=>⟨(incoming.2.2.2.2.2.1 t ht).1,
      (incoming.2.2.2.2.2.1 t ht).2,incoming.2.2.2.2.2.2 t ht⟩)
  let out:=run S mid incomingPaid
  have narrow:=texActualSelectedMovingIncomingAnySlotNarrowAExteriorMaterial hk hp hN hw ha hA hd hh hr hg D enc mid s K jSlot positive Kroom liveSlot A1 Bp head center sign logical
    ownsA ownsB writesA writesB midA midB headRoom headValue words signsMid shortMid slotMid capMid leftMid wallMid outsideMid aRect bRect
  have aOff (z:Int)(hz:z<A2∨A2+Int.ofNat (4*m)<z):out.tapeA z=x.tapeA z:=by
    rw [inMount.2.1]
    exact (narrow.2 incomingPaid le_rfl z hz).trans (congrFun saveA z)
  have inFields:=incoming.2.2.1
  have protect (z:Int):texEpochIncomingSlotProtected hp (out.tapeA z)=texEpochIncomingSlotProtected hp (x.tapeA z):=by
    rw [inMount.2.1,←saveA]
    exact inFields.keepA z
  have obs (z:Int):=texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (protect z)
  have rawB (z:Int):stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (mid.tapeB z):=by
    rw [inMount.2.2.1]; exact inFields.rawB z
  have rightOut (z:Int)(lo:H≤z)(hi:z≤Bc-1):guide (out.tapeB z)=decide (z=Bc-1):=by
    have whole:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (mid.tapeB z) (x.tapeB z) (saveRaw z)
    have equal:=congrArg (fun t:Fin 2=>decide (t=(1:Fin 2))) whole.2.2.2
    have initial:guide (mid.tapeB z)=decide (z=Bc-1):=equal.trans (right z lo hi)
    have current:guide (out.tapeB z)=guide (mid.tapeB z):=
      (texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg).2.2.2.2 _ _ (rawB z)
    exact current.trans initial
  have headerRaw (z:Int)(hz:Bc≤z):stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (x.tapeB z):=by
    rw [rawB z,saveExterior z (rightOff z ((saveCap.trans_lt (by omega : Bc-1<Bc)).trans_le hz))]
  have hdrOut : ((∀ i<e,let w:=out.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e)) ∧
      (e=0 → Hdr.token (out.tapeB Bc)=false)):=by
    refine ⟨?_,?_⟩
    · intro i hi
      have h:=headerRaw (Bc+Int.ofNat i) (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      have fields:=digits.1 i hi
      have t:=congrArg (fun z=>(texChildHeaderPackedWriter hd).token (unitRulerOld hr z)) h
      have f:=congrArg (fun z=>(texChildHeaderPackedWriter hd).first (unitRulerOld hr z)) h
      have l:=congrArg (fun z=>(texChildHeaderPackedWriter hd).last (unitRulerOld hr z)) h
      exact ⟨t.trans fields.1,f.trans fields.2.1,l.trans fields.2.2⟩
    · intro ez
      have h:=headerRaw Bc le_rfl
      have field:=digits.2 ez
      have t:=congrArg (fun z=>(texChildHeaderPackedWriter hd).token (unitRulerOld hr z)) h
      exact t.trans field
  have join:=texActualQuietPhysicalWorkConcatEveryPrefixMaterial S x (originalPaperPreDriver P) source coins wrap cursor ordinal savePaid incomingPaid
    saveWork inMount.2.2.2.2.2.1
  have lowerAll (t:Nat)(ht:t≤savePaid+incomingPaid):W0≤(run S x t).headB:=by
    by_cases first:t≤savePaid
    · exact saveLower t first
    · let d:=t-savePaid
      have h:savePaid+d=t:=by dsimp only [d]; omega
      have hd':d≤incomingPaid:=by dsimp only [d]; omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact (inMount.2.2.2.2.2.2.1 d hd').2.2
  have heldAll (t:Nat)(ht:t≤savePaid+incomingPaid)(z:Int):texEpochIncomingSlotProtected hp ((run S x t).tapeA z)=texEpochIncomingSlotProtected hp (x.tapeA z):=by
    by_cases first:t≤savePaid
    · rw [savePrefixA t first]
    · let d:=t-savePaid
      have h:savePaid+d=t:=by dsimp only [d]; omega
      have hd':d≤incomingPaid:=by dsimp only [d]; omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact (inMount.2.2.2.2.2.2.2 d hd' z).trans (congrArg (texEpochIncomingSlotProtected hp) (congrFun saveA z))
  have exteriorAll (t:Nat)(ht:t≤savePaid+incomingPaid)(z:Int)(hz:z<W0):(run S x t).tapeB z=x.tapeB z:=
    texRefinedUnscannedBExteriorMaterial S x t z (fun i hi=>ne_of_lt (hz.trans_le (lowerAll i (by omega))))
  refine ⟨savePaid,incomingPaid,saveBill,incoming.1,inMount.1,inMount.2.2.2.1.trans inFields.a,inMount.2.2.2.2.1.trans inFields.b,
    ?_,?_,?_,?_,protect,rightOut,hdrOut,join,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,lowerAll,heldAll,exteriorAll,?_,aOff,?_,?_⟩
  · intro j i hi
    rw [inMount.2.1]
    exact inFields.staged j j.isLt i hi
  · intro i hi
    exact (congrArg (fun z=>rulerLowBit (unitRulerBits z)) (obs (A2+Int.ofNat i)).2.1).trans (slot i hi)
  · intro i hi
    exact (obs (A2+Int.ofNat i)).2.2.trans (cap i hi)
  · intro i hi
    have same:=(obs (A2+Int.ofNat i)).1
    exact ⟨(congrArg rulerLowBit same).trans (short i hi).1,
      (congrArg rulerHighBit same).trans (short i hi).2⟩
  · intro t ht
    by_cases first:t≤savePaid
    · exact saveVisits t first
    · let d:=t-savePaid
      have h:savePaid+d=t:=by dsimp only [d]; omega
      have hd':d≤incomingPaid:=by dsimp only [d]; omega
      rw [←h,texActualPhysicalRunAddMaterial]
      exact ⟨(inMount.2.2.2.2.2.2.1 d hd').1,(inMount.2.2.2.2.2.2.1 d hd').2.1⟩
  · intro l i hi
    rw [rawB]
    exact words l i hi
  · intro l z lo hi
    rw [inMount.2.2.1]
    exact inFields.cues l l.isLt z lo hi
  · intro l
    rw [inMount.2.2.1]
    exact (inFields.wallB _).trans (signsMid l)
  · intro i hi
    rw [inMount.2.2.1]
    exact (inFields.wallB _).trans (wallMid i hi)
  · intro i hi
    rw [inMount.2.2.1]
    exact (inFields.leftB _).trans (leftMid i hi)
  · intro z
    rw [rawB]
    exact saveRaw z
  · intro z lo
    have same:out.tapeB z=mid.tapeB z:=(congrFun inMount.2.2.1 z).trans (inFields.outsideB z (Or.inl lo))
    rw [same]
    have wH:W0≤H:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    exact saveExterior z (leftOff _ (lo.le.trans wH))
  · intro z hi
    have h:W0+Int.ofNat (6*m)≤W0+Int.ofNat (8*m):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    have same:out.tapeB z=mid.tapeB z:=(congrFun inMount.2.2.1 z).trans (inFields.outsideB z (Or.inr (h.trans_lt hi)))
    rw [same]
    exact saveExterior z (rightOff z hi)
  · intro ordinaryTrue
    have actualSaved:=savedData ordinaryTrue
    refine ⟨?_,?_⟩
    · intro i hi
      have leftHeld:texEpochRecordLeftRead hg (out.tapeB (H+Int.ofNat i))=texEpochRecordLeftRead hg (mid.tapeB (H+Int.ofNat i)):=by
        rw [inMount.2.2.1]
        exact inFields.leftB _
      have savedAddress:H+Int.ofNat (m+1)=saved:=by
        dsimp only [H,saved]
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]
        omega
      rw [leftHeld]
      by_cases eq:i=m+1
      · subst i
        rw [savedAddress]
        exact actualSaved.1.trans (decide_eq_true rfl).symm
      · have off:H+Int.ofNat i≠saved:=by
          rw [←savedAddress]
          intro same
          have h:Int.ofNat i=Int.ofNat (m+1):=by omega
          exact eq (Int.ofNat_inj.mp h)
        rw [savedOtherLeft _ off]
        exact (savedClean ordinaryTrue i hi).trans (decide_eq_false eq).symm
    · intro l i hi
      rw [rawB]
      exact actualSaved.2 l i hi
  · intro z lo hi
    rw [inMount.2.2.1]
    exact (inFields.wallB z).trans ((saveGuide z (Fin.last k)).trans (reserved z lo hi))
  · intro z off
    rw [inMount.2.2.1]
    exact (inFields.leftB z).trans (savedOtherLeft z off)
  · intro last z
    have zeroPaid:savePaid=0:=by rw [saveBill,last]; rfl
    have midEq:mid=x:=by dsimp only [mid]; rw [zeroPaid]; rfl
    rw [inMount.2.2.1]
    exact (inFields.leftB z).trans (congrArg (fun w=>texEpochRecordLeftRead hg (w.tapeB z)) midEq)

end TwoTapes.Physical.Preparation
