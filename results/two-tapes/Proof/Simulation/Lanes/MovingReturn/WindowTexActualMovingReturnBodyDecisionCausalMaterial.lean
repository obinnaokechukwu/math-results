module
public import WindowTexOriginalActualMovingFullReturnMeasured
public import WindowTexActualMovingReturnDecisionFromBodyMaterial
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual returned moving child body produces its own concrete
decision seed on the original parent W-high pose. No supplied
future chart or independently chosen return body. All measured
local early/stop/lease facts needed by the actual fixed-S mount
are obtained from the literal returned child and contiguous source run. -/
theorem texActualMovingReturnBodyDecisionCausalMaterial {K p a b k g r : Nat} (hk : 0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hB:0<TexFixedArithRaw b) (hp : 0<p) (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<r)
    (D : (Fin (k+1)  →  Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (loB hiB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b))  →  Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (entry : c.state=0) (Aj W Bc B0 : Int) (e m n : Nat) (mp : 0<m) (ep : e≤m) (room : 8≤K)
    (large : 10+k≤n) (atA : c.headA=Aj) (atBc : c.headB=Bc)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (alignment : B0+Int.ofNat (m-1)=Bc-2)
    (ruler : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0  →  H.token (c.tapeB Bc)=false))
    (head : Fin k  →  Nat) (sign : Fin k  →  Bool) (center : Fin k  →  Int)
    (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (within : ∀ l,2*m≤head l ∧ head l≤4*m)
    (headValue : ∀ l,texActualOrientedWindowColumnMaterial (center l) m (sign l) (head l)=v.head l)
    (oldW : ∀ l i,i≤6*m  →  texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) l=
      (v.data l (texActualOrientedWindowColumnMaterial (center l) m (sign l) i),
        decide (texActualOrientedWindowColumnMaterial (center l) m (sign l) i=v.head l)))
    (parentCues : ∀ l z,W≤z  →  z<Bc  →  texEpochLaneGuideRead D hg (c.tapeB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m)))
    (signChart : ∀ l,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (wall : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (childColumns : ∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j=
      (out.data j (v.head j+Int.ofNat i-Int.ofNat (2*m)),decide (v.head j+Int.ofNat i-Int.ofNat (2*m)=out.head j)))
    (ownsA ownsB writesA writesB : Int  →  Prop)
    (leaseA : ∀ i<K*m,ownsA (Aj+Int.ofNat i) ∧ writesA (Aj+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) (cross : ∀ i≤2,ownsB (Bc-Int.ofNat i))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (corridor : ∀ z,W≤z  →  z≤Bc+Int.ofNat e+Int.ofNat (4*m)  →  ownsB z)
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i))
    (guideGrant : ∀ i≤6*m,writesB (W+Int.ofNat i))
    (ALo:Int) (u j:Nat) (up:0<u) (uCap:u≤2*m) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart:∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-1 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (c.tapeB z)=1)=decide (z=Bc-1))
    (arithRuler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (decisionLease:∀ i<u,ownsB (ALo+Int.ofNat i)) :
    let body:=texOriginalActualMovingFullReturnTable (K:=K) hk h0 hN hw ha hA hp hd hh hr hg D E loB hiB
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
    let x:=phaseSpliceView (0:Fin 2) y
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let decision:=texOriginalActualMovingLastDecisionTable (a:=TexActualSuccessShiftA p a) F D hg firstLane guide
    let decisionLocal:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 10 x)
    let d:=((Bc-1)-x.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+u
    let ret:=((Bc-2)-x.headB).toNat+1+1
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
    j<2^u ∧ bodyPaid+decisionPaid≤(2*K+n+45)*m+4+k*(26*m+2*k+8)+(2*n+3)*m := by
  intro body q prefixPaid readPaid limit firstLane cue reacPaid seedRead seed cost bodyPaid y x gr F guide decision decisionLocal d ret decisionPaid z
  obtain ⟨bodyBound,_,bodyEarly,bodyHit,atA',atB',_,zero,_,mirror,_,_,_,_,_,bodyVisits⟩ :=
    texOriginalActualMovingFullReturnMeasured (K:=K) hk h0 hN hw ha hA hp hd hh hr hg D E loB hiB c entry Aj W Bc B0
      e m n mp ep room large atA atBc layout alignment ruler header head sign center v out source start rows actual within headValue oldW parentCues signChart wall
      childColumns ownsA ownsB writesA writesB leaseA leaseB cross headerLease headerGrant corridor recordGrant guideGrant
  have park:ownsA Aj := by
    have bound : 0<K*m:=Nat.mul_pos (by omega) mp
    have own := (leaseA 0 bound).1
    change ownsA (Aj+0) at own
    rw [Int.add_zero] at own
    exact own
  have decCorridor (z':Int) (lo:W+Int.ofNat (6*m)≤z') (hi:z'≤Bc-1) : ownsB z' := by
    apply corridor
    · have h:0≤Int.ofNat (6*m):=Int.natCast_nonneg _
      omega
    · have en:0≤Int.ofNat e:=Int.natCast_nonneg _
      have mn:0≤Int.ofNat (4*m):=Int.natCast_nonneg _
      omega
  obtain ⟨decEarly,decMode,decA,decB,decTapeA,decTapeB,decVisits,jBound,decBound⟩ :=
    texActualMovingReturnDecisionFromBodyMaterial hk b0 hc hb hp hB hd hh hr hg D body seed bodyPaid c
      Aj W Bc ALo m n u j e mp (by omega) up uCap layout arithHigh atA' atB' mirror zero rightChart arithRuler index
      ownsA ownsB writesB park decCorridor decisionLease (guideGrant _ le_rfl)
  refine ⟨bodyEarly,bodyHit,bodyVisits,decEarly,decMode,decVisits,decA,decB.trans atB',decTapeA,decTapeB,jBound,?_⟩
  exact Nat.add_le_add bodyBound decBound

end TwoTapes.Physical.Preparation
