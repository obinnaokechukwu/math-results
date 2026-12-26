module
public import WindowTexActualSelectedEnlargedMovingReturnWallAtReachedMaterial
public import WindowTexActualSelectedEnlargedCompleteCueCoreMaterial
public import WindowTexActualSelectedEnlargedCompleteCoreMovingReturnBranchPrefixAWorkMaterial
public import WindowTexActualMovingReturnSeedAtCodeTwoMaterial
public import WindowTexActualSelectedEnlargedMovingReturnAtReachedBLowerMaterial
public import WindowTexActualReversePhysicalBVisitMaterial
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualSelectedEnlargedCompleteCoreMovingReturnReachedPrefixFenceWorkMaterial {q a b p h g k K opening closing:Nat}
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
    (s j:Nat) (positive:0<s) (room:8≤K) (slotLive:j<2^texShortScale s) (A1 Bp:Int)
    (head:Fin k→Nat) (sign:Fin k→Bool) (center:Fin k→Int)
    (vin vout:TexActualVirtualRecordMaterial k g) (start:Nat) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) start vin=some (vout,rows))
    (ownsA ownsB writesA writesB:Int→Prop) :
    let blocks:=k+10
    let allLanes:=k*(315+2*k)+10
    let ingress:=texActualR6FirstDirectIngressModeCountMaterial k
    let Widths:=texActualSelectedEnlargedCompleteControllerWidthsMaterial k K
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let Q:=q+texActualR6CoreExtraMaterial Widths+texActualEpochGlobalExtraMaterial opening closing+1
    ∀ (old:Table q A BSize)
      (baseRest:Fin (texActualR6CoreExtraMaterial Widths)→Fin A→Fin BSize→Instruction (q+texActualR6CoreExtraMaterial Widths) A BSize)
      (T:TexActualEpochGlobalPhaseTablesMaterial A BSize opening closing)
      (rootEntry:Fin (q+texActualR6CoreExtraMaterial Widths)) (blank:Fin g) (blankWord:Fin BSize)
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
    let lift:=@texActualEpochSentinelOldModeMaterial (q+texActualR6CoreExtraMaterial Widths) opening closing
    let zero:=lift (texActualR6ZeroModeMaterial q Widths)
    let returned:=lift (texActualR6ReturnedModeMaterial q Widths)
    let code:=@texActualLaneGuideCallerCode (TexEpochRecordGuideSize h) (TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) gr
    let prod:=texActualR6StartupSentinelProducerEpochMaterial q opening closing Widths allocatorStop
    let live:=texActualR6StartupSentinelHomeEpochMaterial q opening closing Widths 0
    let done:=texActualR6StartupSentinelHomeEpochMaterial q opening closing Widths 1
    let S:=texActualEpochSentinelTableMaterial core code token T (texActualR6PeekModeMaterial q Widths)
      rootEntry (texActualR6ZeroModeMaterial q Widths) prod live done home rootLow
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (z:Configuration Q A BSize):=texActualNonrootPhysicalWrap (u:=10*BSize^5+1) z (0:Fin 1) ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let u:=texShortScale s
    let n:=k+10
    let Aj:=A1+Int.ofNat (j*(K*m))
    let W:=Bp+Int.ofNat s+Int.ofNat (4*L+1)
    let B0:=Bp+Int.ofNat s+Int.ofNat (4*L+1+((n+1)*m-1))
    let Bc:=Bp+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m)
    let ALo:=Bc-2-Int.ofNat (u-1)
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun w:Fin BSize=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let loB:=fun w:Fin BSize=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin BSize=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let c:=phaseSpliceView (0:Fin 3) x
    x.state=lift (texActualR6CoreModeMaterial q Widths 10 ⟨0,by change 0<texOriginalActualMovingFullReturnCount K k+20; exact Nat.zero_lt_succ (_+19)⟩) →
    x.headA=Aj → x.headB=Bc →
    (∀ i<m,let w:=x.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    (let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr;
      (∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (x.tapeB Bc)=false)) →
    (∀ l,2*m≤head l∧head l≤4*m) →
    (∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=vin.head l) →
    (∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr enc (stationarySlotOld gr (x.tapeB (W+Int.ofNat i))) l=
      (vin.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=vin.head l))) →
    (∀ l z,W≤z → z<Bc → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m))) →
    (∀ l,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ i≤4*m,∀ l,texSharedWindowLaneWord hp hd hh hr enc (stationarySlotOld gr (x.tapeB (Bc+Int.ofNat e+Int.ofNat i))) l=
      (vout.data l (vin.head l+Int.ofNat i-Int.ofNat (2*m)),decide (vin.head l+Int.ofNat i-Int.ofNat (2*m)=vout.head l))) →
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((n+15)*L) → ownsB z∧writesB z) →
    let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D enc loB hiB
    let laneQ:=texOriginalMovingReturnUniformCount k
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let readPaid:=prefixPaid+(max e 1+(4*m+1))
    let limit:=Bc+Int.ofNat e+Int.ofNat (4*m)
    let firstLane : Fin k:=⟨0,hk⟩
    let cue:=W+Int.ofNat (if sign firstLane then head firstLane+2*m else head firstLane-2*m)
    let reacPaid:=(limit-cue).toNat+1+(4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1))
    let seedRead:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)))
    let seed:=phaseSpliceOldCfg (laneQ*(k-1+1)) (phaseSpliceOldCfg 6 seedRead)
    let cost:=fun l : Fin k=>texActualMovingReturnLaneCostMaterial W m (head l) l.val (sign l)
    let bodyPaid:=readPaid+reacPaid+texActualLaneClockMaterial cost k
    let y:=run body seed bodyPaid
    let dSeed:=phaseSpliceView (0:Fin 2) y
    let decision:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg firstLane guide
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 dSeed)
    let d:=((Bc-1)-dSeed.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let ret:=((Bc-2)-dSeed.headB).toNat+1+1
    let decisionPaid:=1+d+ret
    let _z:=run decision decisionLocal decisionPaid
    let paid:=bodyPaid+decisionPaid
    let finish:=run S x paid
    finish.state=(if j+1=2^u then lift (texActualR6MovingLastEntryMaterial q Widths rfl)
      else lift (texActualR6MovingFitModeMaterial q Widths rfl ⟨0,Nat.mul_pos (by decide : 0<90) (Nat.succ_pos (k-1))⟩)) ∧
    (∀ t≤paid,Work t (wrap x)=some (wrap (run S x t),texTwoTapeOriginalQuietReports (run S x) cursor ordinal 0 t)) ∧
    (∀ t≤paid,ownsA (run S x t).headA∧ownsB (run S x t).headB) ∧
    finish.headA=Aj ∧ finish.headB=W+Int.ofNat (6*m) ∧
    j<2^u ∧ bodyPaid+decisionPaid≤(2*K+n+45)*m+4+k*(26*m+2*k+8)+(2*n+3)*m ∧
    (∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (sign l) i;
      texSharedWindowLaneWord hp hd hh hr enc (stationarySlotOld gr (finish.tapeB (W+Int.ofNat i))) l=
        (vout.data l z,decide (z=vout.head l))) ∧
    (∀ l:Fin k,∀ z,W≤z → z≤limit → texEpochLaneGuideRead D hg (finish.tapeB z) l.castSucc=false) ∧
    (∀ z,z<Bc ∧ (z<W∨W+Int.ofNat (6*m)<z) → finish.tapeB z=x.tapeB z) ∧
    (∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (finish.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (x.tapeB z))) ∧
    (∀ z,Bc≤z → texActualMovingHeaderLetterMaterial hd hr hg (finish.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (x.tapeB z)) ∧
    (∀ z,texEpochRecordLeftRead hg (finish.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) ∧
    (∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (finish.tapeA z))=
      consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → finish.tapeA z=x.tapeA z) ∧
    (∀ i<K*m,let w:=finish.tapeA (Aj+Int.ofNat i)
      let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (i=0) ∧ rulerHighBit (unitRulerBits nav)=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin ha0 nav=false ∧
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (finish.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ t≤paid,W≤(run S x t).headB) ∧
    (∀ t≤paid,∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp ((run S x t).tapeA z))=
      consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z))) ∧
    (∀ t≤paid,∀ z,z<W→(run S x t).tapeB z=x.tapeB z) :=by
  intro blocks allLanes ingress Widths A BSize Q old baseRest T rootEntry blank blankWord x
    allocatorStop home rootLow workHigh gr raw base U V read token put unit launch core lift zero returned code prod live done S P wrap Work
    L e m u n Aj W B0 Bc ALo F guide loB hiB c mode atA atB ruler header within headValue oldW parentCues signChart wall
    childColumns rightChart arithRuler index aRect bRect
    body laneQ prefixPaid readPaid limit firstLane cue reacPaid seedRead seed cost bodyPaid y dSeed decision decisionLocal d ret decisionPaid z paid finish
  have localReturn:=texActualSelectedEnlargedMovingReturnAtReachedBLowerMaterial (K:=K) hk ha0 hN hw ha hA h0 hc hb hB hp hd hh hr hg D enc
    x s j positive room slotLive A1 Bp head sign center vin vout source start rows actual ownsA ownsB writesA writesB
    atA atB ruler header within headValue oldW parentCues signChart wall childColumns rightChart arithRuler index aRect bRect
  obtain ⟨early,hit,visits,decEarly,decMode,decVisits,decA,decB,decTA,decTB,jBound,bound,words,zeroCues,off,rawHeld,
    headerHeld,leftHeld,permanent,exterior,navChart,bodyLower,decisionLower⟩:=localReturn
  have seedEq:=texActualMovingReturnSeedAtCodeTwoMaterial (K:=K) (k:=k) (opening:=opening) (closing:=closing) Widths rfl x mode
  have decHit:z.state=texOriginalActualMovingOrdinaryStop∨z.state=texOriginalActualMovingLastStop:=by
    rw [decMode]
    split <;> simp
  have mounted:=texActualSelectedEnlargedCompleteCoreMovingReturnBranchPrefixAWorkMaterial (K:=K)
    hg ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hs hinner D enc hk source coins ordinal coin cursor latch ownsA (fun z=>ownsB z∧W≤z)
    old baseRest T rootEntry blank blankWord x seed bodyPaid decisionPaid seedEq early hit
    (fun t ht=>⟨(visits t ht).1,(visits t ht).2,bodyLower t ht⟩) decEarly decHit
    (fun t ht=>⟨(decVisits t ht).1,(decVisits t ht).2,decisionLower t ht⟩)
  obtain ⟨_branches,ma,mb,mha,mhb,work,allVisits,branch,allHeld⟩:=mounted
  have tapeA:finish.tapeA=y.tapeA:=ma.trans decTA
  have tapeB:finish.tapeB=y.tapeB:=mb.trans decTB
  have stateEq:finish.state=(if z.state=texOriginalActualMovingOrdinaryStop then
    lift (texActualR6MovingFitModeMaterial q Widths rfl ⟨0,Nat.mul_pos (by decide : 0<90) (Nat.succ_pos (k-1))⟩)
    else lift (texActualR6MovingLastEntryMaterial q Widths rfl)):=branch
  have dMode:z.state=(if j+1=2^u then texOriginalActualMovingLastStop else texOriginalActualMovingOrdinaryStop):=decMode
  rw [dMode] at stateEq
  have resultMode:finish.state=(if j+1=2^u then lift (texActualR6MovingLastEntryMaterial q Widths rfl)
    else lift (texActualR6MovingFitModeMaterial q Widths rfl ⟨0,Nat.mul_pos (by decide : 0<90) (Nat.succ_pos (k-1))⟩)):=by
    by_cases h:j+1=2^u
    · rw [ite_eq_left h] at stateEq ⊢
      rw [ite_eq_right (show texOriginalActualMovingLastStop≠texOriginalActualMovingOrdinaryStop by decide)] at stateEq
      exact stateEq
    · rw [ite_eq_right h] at stateEq ⊢
      rw [ite_eq_left rfl] at stateEq
      exact stateEq
  have wallReceipt:=texActualSelectedEnlargedMovingReturnWallAtReachedMaterial (K:=K) hk ha0 hN hw ha hA h0 hc hb hB hp hd hh hr hg D enc
    x s j positive room slotLive A1 Bp head sign center vin vout source start rows actual ownsA ownsB writesA writesB
    atA atB ruler header within headValue oldW parentCues signChart wall childColumns rightChart arithRuler index aRect bRect
  refine ⟨resultMode,work,(fun t ht=>⟨(allVisits t ht).1,(allVisits t ht).2.1⟩),mha.trans decA,mhb.trans decB,jBound,bound,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,(fun t ht=>(allVisits t ht).2.2),allHeld,?_⟩
  · rw [tapeB]
    exact words
  · rw [tapeB]
    exact zeroCues
  · rw [tapeB]
    exact off
  · rw [tapeB]
    exact rawHeld
  · rw [tapeB]
    exact headerHeld
  · rw [tapeB]
    exact leftHeld
  · rw [tapeA]
    exact permanent
  · rw [tapeA]
    exact exterior
  · rw [tapeA]
    exact navChart
  · rw [tapeB]
    exact wallReceipt.1
  · intro t ht z hz
    exact texRefinedUnscannedBExteriorMaterial S x t z (fun i hi=>ne_of_lt (hz.trans_le (allVisits i (by omega)).2.2))

end TwoTapes.Physical.Preparation
