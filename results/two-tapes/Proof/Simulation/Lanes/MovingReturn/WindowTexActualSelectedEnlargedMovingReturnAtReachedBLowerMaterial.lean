module
public import WindowTexActualMovingReturnBodyDecisionCausalMaterial
public import WindowTexActualEnlargedMovingReturnGrantsMaterial
public import WindowTexActualSelectedStrictChildInputFromReachedColumnsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected moving returned child, same physical resumed code2
seed, true physical chart and accepted strict child source block.
All original return and counter-decision leases derive from the
enlarged parent. The two native measured receipts refer to the
same literal deterministic run and exact clock. -/
theorem texActualSelectedEnlargedMovingReturnAtReachedBLowerMaterial {q K p a b k g r:Nat} (hk:0<k)
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hB:0<TexFixedArithRaw b)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (x:Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (s j:Nat) (positive:0<s) (room:8≤K) (live:j<2^texShortScale s) (A1 Bp:Int)
    (head:Fin k→Nat) (sign:Fin k→Bool) (center:Fin k→Int)
    (v out:TexActualVirtualRecordMaterial k g)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start:Nat) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source (2^texShortExponent s) start v=some (out,rows))
    (ownsA ownsB writesA writesB:Int→Prop) :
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
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=(1:Fin 2))
    let loB:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let hiB:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w)))
    let c:=phaseSpliceView (0:Fin 3) x
    x.headA=Aj → x.headB=Bc →
    (∀ i<m,let w:=x.tapeB (B0+Int.ofNat i);loB w=decide (i=0)∧hiB w=decide (i+1=m)) →
    (let H:=texActualLateMovingFullHeaderWriterMaterial hd hr gr;
      (∀ i<e,let w:=x.tapeB (Bc+Int.ofNat i);H.token w=true∧H.first w=decide (i=0)∧H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (x.tapeB Bc)=false)) →
    (∀ l,2*m≤head l∧head l≤4*m) →
    (∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l) →
    (∀ l i,i≤6*m → texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (x.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l))) →
    (∀ l z,W≤z → z<Bc → texEpochLaneGuideRead D hg (x.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m))) →
    (∀ l,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) →
    (∀ i≤6*m,texEpochLaneGuideRead D hg (x.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) →
    (∀ i≤4*m,∀ l,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (x.tapeB (Bc+Int.ofNat e+Int.ofNat i))) l=
      (out.data l (v.head l+Int.ofNat i-Int.ofNat (2*m)),decide (v.head l+Int.ofNat i-Int.ofNat (2*m)=out.head l))) →
    (∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) →
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) →
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=j →
    (∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z) →
    (∀ z,Bp≤z → z<Bp+Int.ofNat ((n+15)*L) → ownsB z∧writesB z) →
    let body:=texOriginalActualMovingFullReturnTable (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D E loB hiB
    let q:=texOriginalMovingReturnUniformCount k
    let prefixPaid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2+(2+(4*m+2)+(4*m+1+2))
    let readPaid:=prefixPaid+(max e 1+(4*m+1))
    let limit:=Bc+Int.ofNat e+Int.ofNat (4*m)
    let firstLane : Fin k:=⟨0,hk⟩
    let cue:=W+Int.ofNat (if sign firstLane then head firstLane+2*m else head firstLane-2*m)
    let reacPaid:=(limit-cue).toNat+1+(4*m+1+((W+Int.ofNat (6*m)-cue).toNat+1))
    let seedRead:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 16 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)))
    let seed:=phaseSpliceOldCfg (q*(k-1+1)) (phaseSpliceOldCfg 6 seedRead)
    let cost:=fun l : Fin k=>texActualMovingReturnLaneCostMaterial W m (head l) l.val (sign l)
    let bodyPaid:=readPaid+reacPaid+texActualLaneClockMaterial cost k
    let y:=run body seed bodyPaid
    let dSeed:=phaseSpliceView (0:Fin 2) y
    let decision:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg firstLane guide
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 dSeed)
    let d:=((Bc-1)-dSeed.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let ret:=((Bc-2)-dSeed.headB).toNat+1+1
    let decisionPaid:=1+d+ret
    let z:=run decision decisionLocal decisionPaid
    (∀ t<bodyPaid,(run body seed t).state≠texOriginalActualMovingFullReturnPositiveStop K k ∧
       (run body seed t).state≠texOriginalActualMovingFullReturnNegativeStop K k) ∧
    (y.state=texOriginalActualMovingFullReturnPositiveStop K k ∨ y.state=texOriginalActualMovingFullReturnNegativeStop K k) ∧
    (∀ t≤bodyPaid,ownsA (run body seed t).headA∧ownsB (run body seed t).headB) ∧
    (∀ t<decisionPaid,(run decision decisionLocal t).state≠texOriginalActualMovingOrdinaryStop ∧
       (run decision decisionLocal t).state≠texOriginalActualMovingLastStop) ∧
    z.state=(if j+1=2^u then texOriginalActualMovingLastStop else texOriginalActualMovingOrdinaryStop) ∧
    (∀ t≤decisionPaid,ownsA (run decision decisionLocal t).headA∧ownsB (run decision decisionLocal t).headB) ∧
    z.headA=Aj ∧ z.headB=W+Int.ofNat (6*m) ∧ z.tapeA=y.tapeA ∧ z.tapeB=y.tapeB ∧
    j<2^u ∧ bodyPaid+decisionPaid≤(2*K+n+45)*m+4+k*(26*m+2*k+8)+(2*n+3)*m ∧
    (∀ l i,i≤6*m → let z:=texActualOrientedWindowColumnMaterial (center l) m (sign l) i;
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (y.tapeB (W+Int.ofNat i))) l=
        (out.data l z,decide (z=out.head l))) ∧
    (∀ l:Fin k,∀ z,W≤z → z≤limit → texEpochLaneGuideRead D hg (y.tapeB z) l.castSucc=false) ∧
    (∀ z,z<Bc ∧ (z<W∨W+Int.ofNat (6*m)<z) → y.tapeB z=x.tapeB z) ∧
    (∀ z,z<Bc → texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (x.tapeB z))) ∧
    (∀ z,Bc≤z → texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (x.tapeB z)) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (x.tapeB z)) ∧
    (∀ z,consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z))=
      consumedPackedKeepB ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠Aj+Int.ofNat i) → y.tapeA z=x.tapeA z) ∧
    (∀ i<K*m,let w:=y.tapeA (Aj+Int.ofNat i)
      let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp w
      rulerLowBit (unitRulerBits nav)=decide (i=0) ∧ rulerHighBit (unitRulerBits nav)=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin ha0 nav=false ∧
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ t≤bodyPaid,W≤(run body seed t).headB) ∧
    (∀ t≤decisionPaid,W≤(run decision decisionLocal t).headB) :=by
  intro L e m u n Aj W B0 Bc ALo gr F guide loB hiB c atA atB ruler header within headValue oldW parentCues signChart wall
    childColumns rightChart arithRuler index aRect bRect
    body laneQ prefixPaid readPaid limit firstLane cue reacPaid seedRead seed cost bodyPaid y dSeed decision decisionLocal d ret decisionPaid z
  obtain ⟨mp,ep,up,uCap,layout,alignment,arithHigh,leaseA,leaseB,cross,headerLease,headerGrant,corridor,recordGrant,guideGrant,decisionLease,_caller⟩:=
    texActualEnlargedMovingReturnGrantsMaterial s k K j positive room live A1 Bp ownsA ownsB writesA writesB aRect bRect
  have span (z:Int)(lo:W≤z)(hi:z≤Bc+Int.ofNat e+Int.ofNat (4*m)):ownsB z:=(corridor z lo hi).1
  have big:10+k≤n:=by dsimp only [n]; omega
  have full:=texOriginalActualMovingFullReturnMeasured (K:=K) hk ha0 hN hw ha hA hp hd hh hr hg D E loB hiB c rfl Aj W Bc B0
    e m n mp ep room big atA atB layout alignment ruler header head sign center v out source start rows actual within headValue oldW parentCues signChart wall
    childColumns ownsA ownsB writesA writesB leaseA leaseB cross headerLease headerGrant span recordGrant guideGrant
  have wallFit:W+Int.ofNat (8*m)≤Bc-1:=by
    have layout':Bc=W+Int.ofNat ((n+2)*m):=layout
    rw [layout']
    exact (texActualEnlargedMovingSaverIncomingGrantsMaterial s k K positive room A1 Bp ownsA ownsB writesA writesB aRect bRect).2.2.2.2.2
  have mp':0<m:=mp
  have up':0<u:=up
  have uCap':u≤2*m:=uCap
  have wB0:W≤B0:=by
    dsimp only [W,B0]
    rw [show Int.ofNat (4*L+1+((n+1)*m-1))=Int.ofNat (4*L+1)+Int.ofNat ((n+1)*m-1) from (Int.ofNat_add_ofNat _ _).symm]
    rw [←Int.add_assoc]
    exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
  have shortVisit (i:Nat)(hi:i<m):ownsB (B0+Int.ofNat i)∧W≤B0+Int.ofNat i:=
    ⟨leaseB i hi,wB0.trans (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))⟩
  have crossVisit (i:Nat)(hi:i≤2):ownsB (Bc-Int.ofNat i)∧W≤Bc-Int.ofNat i:=by
    have hi':Int.ofNat i≤Int.ofNat (8*m):=Int.ofNat_le.mpr (show i≤8*m by omega)
    have one:Int.ofNat (8*m)≥Int.ofNat 2:=Int.ofNat_le.mpr (show 2≤8*m by omega)
    exact ⟨cross i hi,by omega⟩
  have headerVisit (i:Nat)(hi:i≤e):ownsB (Bc+Int.ofNat i)∧W≤Bc+Int.ofNat i:=by
    have nn:0≤Int.ofNat (8*m):=Int.ofNat_le.mpr (Nat.zero_le _)
    have ni:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    exact ⟨headerLease i hi,by omega⟩
  have decisionVisit (i:Nat)(hi:i<u):ownsB (ALo+Int.ofNat i)∧W≤ALo+Int.ofNat i:=by
    have strong:u-1+3≤8*m:=by omega
    have castStrong:Int.ofNat (u-1)+3≤Int.ofNat (8*m):=by
      have c:Int.ofNat (u-1+3)≤Int.ofNat (8*m):=Int.ofNat_le.mpr strong
      rw [show Int.ofNat (u-1+3)=Int.ofNat (u-1)+3 from (Int.ofNat_add_ofNat _ _).symm] at c
      exact c
    have nn:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    exact ⟨decisionLease i hi,by dsimp only [ALo]; omega⟩
  have dec:=texActualMovingReturnBodyDecisionCausalMaterial (K:=K) hk ha0 hN hw ha hA b0 hc hb hB hp hd hh hr hg D E loB hiB c rfl Aj W Bc B0
    e m n mp ep room big atA atB layout alignment ruler header head sign center v out source start rows actual within headValue oldW parentCues signChart wall
    childColumns ownsA (fun z=>ownsB z∧W≤z) writesA writesB leaseA shortVisit crossVisit headerVisit headerGrant
    (fun z lo hi=>⟨span z lo hi,lo⟩) recordGrant guideGrant ALo u j up uCap arithHigh
    rightChart arithRuler index decisionVisit
  obtain ⟨early,hit,visits,decEarly,decMode,decVisits,decA,decB,decTA,decTB,jBound,bound⟩:=dec
  obtain ⟨_b,_pos,_early,_hit,_a,_bb,words,zero,off,rawHeld,headerHeld,leftHeld,permanent,exterior,navChart,_visits⟩:=full
  exact ⟨early,hit,(fun t ht=>⟨(visits t ht).1,(visits t ht).2.1⟩),
    decEarly,decMode,(fun t ht=>⟨(decVisits t ht).1,(decVisits t ht).2.1⟩),
    decA,decB,decTA,decTB,jBound,bound,words,zero,off,rawHeld,headerHeld,leftHeld,permanent,exterior,navChart,
    (fun t ht=>(visits t ht).2.2),(fun t ht=>(decVisits t ht).2.2)⟩

end TwoTapes.Physical.Preparation
