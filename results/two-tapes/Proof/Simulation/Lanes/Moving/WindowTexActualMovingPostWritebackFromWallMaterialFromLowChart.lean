module
public import WindowTexActualAllMovingWritebackAdvanceMaterial
public import WindowTexActualMovingWritebackPaddedLaneMeasuredMaterialFromLowChart
public import WindowTexActualAllMovingWritebackPrefixLaneExteriorMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualAllMovingWritebackMeasuredMaterial
public import WindowTexActualMovingPostWritebackFromWallMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualAllMovingWritebackAdvanceMaterialFromLowChart {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (c : Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (A1 D0 W : Int) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (lane:Fin k) (x:Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (inv:TexActualAllMovingWritebackPrefixLaneExteriorMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c lane.val x) :
    let qn:=texOriginalActualMovingWritebackUniformCount k
    let pStop:Fin qn:=⟨qn-2,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
    let nStop:Fin qn:=⟨qn-1,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
    let bank:=texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E lane
    let cost:=texOriginalActualMovingWritebackLanePaid lane.val m K L n A1 D0 W (trail lane) (reverse lane) (counts lane)
    let out:=run bank x cost
    (∀t<cost,(run bank x t).state≠pStop∧(run bank x t).state≠nStop)∧
    (out.state=pStop∨out.state=nStop)∧
    (∀t≤cost,ownsA (run bank x t).headA∧ownsB (run bank x t).headB)∧
    TexActualAllMovingWritebackPrefixLaneExteriorMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c (lane.val+1)
      (phaseSpliceView (⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩:Fin qn) out) := by
  intro qn pStop nStop bank cost out
  have ADataAway(i t:Nat):∀d≤6*m,A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t≠A1+Int.ofNat d:=by
    intro d dh eq
    have width:8*m≤K*m:=Nat.mul_le_mul_right m Kp
    have base:K*m≤(1+i)*(K*m):=by rw [Nat.add_mul,Nat.one_mul]; omega
    change A1+(((1+i)*(K*m):Nat):Int)+(t:Int)=A1+(d:Int) at eq
    omega
  unfold TexActualAllMovingWritebackPrefixLaneExteriorMaterial at inv ⊢
  obtain ⟨mode,atAX,atBX,oldEmit,oldRemain,pending,ext,outer,raw,prot,outside,laneExterior⟩:=inv
  let view:=phaseSpliceView (0:Fin 2) x
  have af(z:Int):=texActualMovingStageObserversHeldMaterial hN hw ha hA hp (x.tapeA z) (c.tapeA z) (prot z)
  have bf(z:Int):texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z):=by unfold texEpochRecordLeftRead; rw [outer z]
  have gf(z:Int)(j:Fin (k+1)):texEpochLaneGuideRead D hg (x.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j:=by unfold texEpochLaneGuideRead texEpochRecordGuideRead; rw [outer z]
  have nextChart:TexActualMovingPostParentLowChartMaterial A1 slots K m
    (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) view:=by
    intro i hi t ht
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (x.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
    rw [(af _).2.1]
    exact chart i hi t ht
  have result:=texActualMovingWritebackPaddedLaneMeasuredMaterialFromLowChart h0 hN hw ha hA hp hd hh hr hg D E lane (reverse lane)
    view rfl A1 D0 W (W+Int.ofNat (8*m+1+lane.val)) (trail lane) L K m slots n mp (by omega) stopLive
    atAX atBX layout rfl ((gf _ _).trans (signRead lane))
    (fun i hi=>by
      change rulerLowBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i)))=decide (i=0)∧
        rulerHighBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat i)))=decide (i+1=m)
      rw [(af _).1]
      exact firstShort i hi)
    (counts lane) (fun i hi=>countLe lane i hi)
    nextChart
    (fun i hi=>((af _).2.2).trans (flags i hi))
    (fun i hi t ht=>by
      change rulerHighBit (texActualDetectorFixedShortRead hp ha hA (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m)
      rw [(af _).1]
      exact short i hi t ht)
    (fun i hi t ht=>by
      change (texEpochIncomingSlotDatum hp E (x.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i)
      rw [outside _ (ADataAway i t)]
      exact valid lane i hi t ht)
    (fun i hi=>((af _).2.2).trans (cap i hi))
    (fun z lo hi=>by
      change texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (x.tapeA z)=decide (z=A1)
      unfold texActualRetainedOriginReadMaterial
      rw [(af z).2.1]
      exact home z lo hi)
    (fun z lo hi=>(bf z).trans (wLeft lane z lo hi))
    (fun z lo hi=>(bf z).trans (sLeft z lo hi))
    (fun z lo hi=>(gf z _).trans (wWall z lo hi))
    (fun z lo hi=>(gf z _).trans (clear z lo hi))
    (fun z lo hi=>(gf z _).trans (trailChart lane z lo hi))
    (inside lane) ownsA ownsB writesA writesB leaseA homeLease stageGrant (leaseB lane) (grant lane)
  have state0:x.state=(⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)):=Fin.ext mode
  have seedEq:(⟨⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩,view.tapeA,view.tapeB,view.headA,view.headB⟩:Configuration qn _ _)=x:=by
    have eta:x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩:=by cases x; rfl
    conv_rhs => rw [eta,state0]
    rfl
  rw [seedEq] at result
  obtain ⟨early,hit,visit,ax,bx,em,rem,other,off,g,r,p,a⟩:=result
  refine ⟨early,?_,visit,rfl,ax,bx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases h:reverse lane=true
    · exact Or.inr (hit.trans (ite_eq_left h))
    · exact Or.inl (hit.trans (ite_eq_right h))
  · intro j hj i hi t ht
    by_cases eq:j=lane
    · subst j
      exact (em i hi t ht).trans (congrArg
        (fun w=>( (texEpochIncomingSlotDatum hp E w lane).1,false))
        (outside _ (ADataAway i t)))
    · exact (other j eq _).trans (oldEmit j (by
        have ne:j.val≠lane.val:=fun e=>eq (Fin.ext e); omega) i hi t ht)
  · intro j hj i hi
    by_cases eq:j=lane
    · subst j
      exact (rem i hi).trans (pending lane le_rfl _)
    · exact (other j eq _).trans (oldRemain j (by
        have ne:j.val≠lane.val:=fun e=>eq (Fin.ext e); omega) i hi)
  · intro j hj z
    have ne:j≠lane:=by intro eq; subst j; omega
    exact (other j ne z).trans (pending j (by omega) z)
  · intro z hz
    exact (off z (fun d dh eq=>by
      have h:=inside lane d dh
      rcases hz with hL|hR
      · omega
      · omega)).trans (ext z hz)
  · intro z; exact (g z).trans (outer z)
  · intro z; exact (r z).trans (raw z)
  · intro z; exact (p z).trans (prot z)
  · intro z hz; exact (a z hz).trans (outside z hz)
  · intro j z away
    by_cases eq:j=lane
    · subst j
      exact (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) w) lane) (off z away)).trans (laneExterior lane z away)
    · exact (other j eq z).trans (laneExterior j z away)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualAllMovingWritebackMeasuredMaterialFromLowChart {p a b k g r : Nat} (hk:0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (c : Configuration (texOriginalActualMovingWritebackUniformCount k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state.val=0) (A1 D0 W : Int) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=c.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c)
    (flags:∀i≤n,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (c.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (c.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (clear:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=false)
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d)) :
    let T:=texOriginalActualAllMovingWritebackTable hk h0 hN hw ha hA hp hd hh hr hg D E
  let cost:=fun j:Fin k=>texOriginalActualMovingWritebackLanePaid j.val m K L n A1 D0 W (trail j) (reverse j) (counts j)
  let paid:=texActualLaneClockMaterial cost k
  let seed:=texActualFixedLanePrefixSeedMaterial c (k-1)
  let R:=run T seed
  let y:=R paid
  let P:=texOriginalActualAllMovingWritebackPositiveStop k
  let Q:=texOriginalActualAllMovingWritebackNegativeStop k
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  let Emit:=fun (j:Fin k) (i t:Nat)=>texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) i+t)
  let Remain:=fun (j:Fin k) (i:Nat)=>texWindowTemplateBAddress (reverse j) (texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) n)) i
  (∀t<paid,(R t).state≠P∧(R t).state≠Q)∧(y.state=P∨y.state=Q)∧
  (∀t≤paid,ownsA (R t).headA∧ownsB (R t).headB)∧y.headA=A1∧y.headB=W+Int.ofNat (6*m)∧
  (∀j:Fin k,∀i<n,∀t<counts j i,word (y.tapeB (Emit j i t)) j=
     ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) j).1,false))∧
  (∀j:Fin k,∀i≤6*m,word (y.tapeB (Remain j i)) j=word (c.tapeB (W+Int.ofNat i)) j)∧
  (∀z,z<D0∨D0+Int.ofNat (4*L)<z → y.tapeB z=c.tapeB z)∧
  (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z))∧
  (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))∧
  (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z))∧
  (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z)∧
  (∀lane:Fin k,∀z,(∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,
    z≠texWindowTemplateBAddress (reverse lane) (trail lane) d)→word (y.tapeB z) lane=word (c.tapeB z) lane) := by
  intro T cost paid seed R y P Q word Emit Remain
  let qn:=texOriginalActualMovingWritebackUniformCount k
  let pStop:Fin qn:=⟨qn-2,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let nStop:Fin qn:=⟨qn-1,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let launch:Fin qn:=⟨0,by unfold qn texOriginalActualMovingWritebackUniformCount; omega⟩
  let banks:=fun j:Fin k=>texOriginalActualMovingWritebackPaddedLane h0 hN hw ha hA hp hd hh hr hg D E j
  let start:=texActualLaneStartMaterial banks launch cost c
  let State:=fun (j:Nat)(x:Configuration qn (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))=>
    TexActualAllMovingWritebackPrefixLaneExteriorMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c j x
  have step(lane:Fin k)(x:Configuration qn (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))(inv:State lane.val x):
      let out:=run (banks lane) x (cost lane)
      (∀t<cost lane,(run (banks lane) x t).state≠pStop∧(run (banks lane) x t).state≠nStop)∧
      (out.state=pStop∨out.state=nStop)∧
      (∀t≤cost lane,ownsA (run (banks lane) x t).headA∧ownsB (run (banks lane) x t).headB)∧
      State (lane.val+1) (phaseSpliceView launch out) :=
    texActualAllMovingWritebackAdvanceMaterialFromLowChart h0 hN hw ha hA hp hd hh hr hg D E reverse c A1 D0 W trail L K m slots n
      mp Kp stopLive layout signRead firstShort counts countLe chart flags short valid cap home wLeft sLeft wWall clear trailChart inside
      ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant lane x inv
  have causal:∀j≤k,State j (start j):=by
    intro j
    induction j with
    | zero=>
      intro _
      exact texActualAllMovingWritebackPrefixLaneExteriorInitialMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c entry atA atWall
    | succ j ih=>
      intro hj
      have lt:j<k:=by omega
      let lane:Fin k:=⟨j,lt⟩
      have h:State (j+1) (phaseSpliceView launch (run (banks lane) (start j) (cost lane))):=
        (step lane (start j) (ih (by omega))).2.2.2
      change State (j+1) (texActualLaneStartMaterial banks launch cost c (j+1))
      rw [texActualLaneStartMaterial,dite_eq_left lt]
      exact h
  have each(j:Fin k):=step j (start j.val) (causal j.val j.isLt.le)
  have measured:∀j:Fin k,let Qrun:=run (banks j) (start j.val)
      ((Qrun (cost j)).state=pStop∨(Qrun (cost j)).state=nStop)∧
      (∀t<cost j,(Qrun t).state≠pStop∧(Qrun t).state≠nStop)∧
      (∀t≤cost j,ownsA (Qrun t).headA∧ownsB (Qrun t).headB):=fun j=>⟨(each j).2.1,(each j).1,(each j).2.2.1⟩
  have positive:∀j,0<cost j:=by
    intro j
    dsimp [cost,texOriginalActualMovingWritebackLanePaid]
    omega
  have lastLt:k-1<k:=by omega
  have nEq:k-1+1=k:=by omega
  have paidEq:texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1):=congrArg (texActualLaneClockMaterial cost) nEq.symm
  let j:Fin k:=⟨k-1,lastLt⟩
  obtain ⟨pose,term,early,visits⟩:=texActualFixedLanePrefixMeasuredMaterial banks pStop nStop launch cost positive c ownsA ownsB measured (k-1) lastLt
  let out:=run (banks j) (start j.val) (cost j)
  have endExact:y=phaseSpliceNewCfg (qn*(k-1)) out:=by
    change run T seed (texActualLaneClockMaterial cost k)=_
    rw [paidEq]
    exact pose
  have final:State (j.val+1) (phaseSpliceView launch out):=(each j).2.2.2
  obtain ⟨_,a,b,em,rm,_,ext,g,r,p,aOut,laneExterior⟩:=final
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact early t (by rw [nEq]; exact ht)
  · change (run T seed (texActualLaneClockMaterial cost k)).state=P∨(run T seed (texActualLaneClockMaterial cost k)).state=Q
    rw [paidEq]
    exact term
  · intro t ht
    exact visits t (by rw [nEq]; exact ht)
  · rw [endExact]; exact a
  · rw [endExact]; exact b
  · intro lane i hi t ht
    rw [endExact]
    exact em lane (by dsimp [j]; omega) i hi t ht
  · intro lane i hi
    rw [endExact]
    exact rm lane (by dsimp [j]; omega) i hi
  · rw [endExact]; exact ext
  · rw [endExact]; exact g
  · rw [endExact]; exact r
  · rw [endExact]; exact p
  · rw [endExact]; exact aOut
  · rw [endExact]; exact laneExterior

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingPostWritebackFromWallMaterialFromLowChart {p a b k g r : Nat} (hk:0<k)
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (base : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (resetPaid:Nat) (A1 ALo D0 W : Int) (u:Nat) (trail:Fin k → Int) (L K m slots n : Nat)
    (mp:0<m) (Kp:8≤K) (stopLive:1+n<slots)
    (layout:W=D0+Int.ofNat (4*L)+1)
    (signRead:∀lane:Fin k,texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse lane)
    (firstShort:∀i<m,let w:=base.tapeA (A1+Int.ofNat i); rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (counts:Fin k → Nat → Nat) (countLe:∀lane i,i<n → counts lane i≤m)
    (chart:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) base)
    (flags:∀i≤n,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (short:∀i<n,∀t<m,rulerHighBit (texActualDetectorFixedShortRead hp ha hA
      (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)))=decide (t+1=m))
    (valid:∀lane:Fin k,∀i<n,∀t<m,(texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).2=decide (t<counts lane i))
    (cap:∀i≤6*m,texEpochSlotOneWindowCap (base.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (home:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) →
      texActualRetainedOriginReadMaterial h0 hN hw ha hA hp (base.tapeA z)=decide (z=A1))
    (wLeft:∀lane:Fin k,∀z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (sLeft:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochRecordLeftRead hg (base.tapeB z)=decide (z=D0))
    (wWall:∀z,W≤z → z≤W+Int.ofNat (6*m) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (station:∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=D0+Int.ofNat (4*L)))
    (trailChart:∀lane:Fin k,∀z,D0≤z → z≤D0+Int.ofNat (4*L) → texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=decide (z=trail lane))
    (inside:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,D0≤texWindowTemplateBAddress (reverse lane) (trail lane) d∧
      texWindowTemplateBAddress (reverse lane) (trail lane) d≤D0+Int.ofNat (4*L))
    (ownsA ownsB writesA writesB:Int → Prop)
    (leaseA:∀i<slots,∀t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (homeLease:∀z,A1≤z → (z≤A1+Int.ofNat ((1+n)*(K*m))∨z≤A1+Int.ofNat (6*m)) → ownsA z)
    (stageGrant:∀i≤6*m,writesA (A1+Int.ofNat i))
    (leaseB:∀lane:Fin k,∀z,D0≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant:∀lane:Fin k,∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,writesB (texWindowTemplateBAddress (reverse lane) (trail lane) d))
    (near:W≤ALo) (arithAway:W+Int.ofNat (6*m)<ALo)
    (resetA:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headA=A1)
    (resetB:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).headB=ALo)
    (resetTapeA:(texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid).tapeA=base.tapeA)
    (resetHeld:let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
      let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,G.oldWord (mid.tapeB v)=G.oldWord (base.tapeB v))
    (resetOutside:let mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
      ∀ v,(∀ i<u,v≠ALo+Int.ofNat i) → mid.tapeB v=base.tapeB v)
    (leftReset:∀ v,W≤v → v≤ALo → texEpochRecordLeftRead hg (base.tapeB v)=decide (v=W))
    (wallPark:ownsA A1)
    (wallLease:∀ v,D0≤v → (v≤ALo∨v≤W+Int.ofNat (6*m)) → ownsB v)
    (wallGrant:writesB (D0+Int.ofNat (4*L))) :
    let _mid:=texActualConcreteMovingPostResetReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid
    let wallOut:=texActualConcreteMovingPostWallReachedMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid W m
    let c:=phaseSpliceView (⟨0,by unfold texOriginalActualMovingWritebackUniformCount; omega⟩:Fin (texOriginalActualMovingWritebackUniformCount k)) wallOut
    let T:=texOriginalActualAllMovingWritebackTable (b:=TexFixedArithRaw b) hk h0 hN hw ha hA hp hd hh hr hg D E
  let cost:=fun j:Fin k=>texOriginalActualMovingWritebackLanePaid j.val m K L n A1 D0 W (trail j) (reverse j) (counts j)
  let paid:=texActualLaneClockMaterial cost k
  let seed:=texActualFixedLanePrefixSeedMaterial c (k-1)
  let R:=run T seed
  let y:=R paid
  let P:=texOriginalActualAllMovingWritebackPositiveStop k
  let Q:=texOriginalActualAllMovingWritebackNegativeStop k
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  let Emit:=fun (j:Fin k) (i t:Nat)=>texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) i+t)
  let Remain:=fun (j:Fin k) (i:Nat)=>texWindowTemplateBAddress (reverse j) (texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) n)) i
  (∀t<paid,(R t).state≠P∧(R t).state≠Q)∧(y.state=P∨y.state=Q)∧
  (∀t≤paid,ownsA (R t).headA∧ownsB (R t).headB)∧y.headA=A1∧y.headB=W+Int.ofNat (6*m)∧
  (∀j:Fin k,∀i<n,∀t<counts j i,word (y.tapeB (Emit j i t)) j=
     ((texEpochIncomingSlotDatum hp E (base.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) j).1,false))∧
  (∀j:Fin k,∀i≤6*m,word (y.tapeB (Remain j i)) j=word (base.tapeB (W+Int.ofNat i)) j)∧
  (∀z,z<D0∨D0+Int.ofNat (4*L)<z → y.tapeB z=c.tapeB z)∧
  (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z))∧
  (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))∧
  (∀z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z))∧
  (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → y.tapeA z=c.tapeA z)∧
  (∀lane:Fin k,∀z,z<ALo→(∀d≤texOriginalActualEmittedCount (counts lane) n+6*m,
    z≠texWindowTemplateBAddress (reverse lane) (trail lane) d)→word (y.tapeB z) lane=word (base.tapeB z) lane) := by
  intro mid wallOut c T cost paid seed R y P Q word Emit Remain
  obtain ⟨_,_,wA,wB,wTape,wClear,wOff,wOther,wLeftSame,wRaw⟩:=
    texActualMovingPostWallFromResetMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E base resetPaid A1 ALo D0 W L m mp
      layout near resetA resetB resetHeld leftReset wWall station ownsA ownsB writesB wallPark wallLease wallGrant
  have aSame:c.tapeA=base.tapeA:=wTape.trans resetTapeA
  have aAt:c.headA=A1:=wA.trans resetA
  have bAt:c.headB=W+Int.ofNat (6*m):=wB
  have normalized(v:Int):=texActualConcreteCountdownNormalizedObserversMaterial hk hg b0 hc hb hp hB hd hh hr E
    (mid.tapeB v) (base.tapeB v) (resetHeld v)
  have samePayload(v:Int):stationarySlotPayload (texEpochRecordGuidePos hg) (mid.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (base.tapeB v):=
    (normalized v).2.2.2.2.2.1
  have sameGuide(v:Int)(j:Fin (k+1)):texEpochLaneGuideRead D hg (mid.tapeB v) j=texEpochLaneGuideRead D hg (base.tapeB v) j:=by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [samePayload v]
  have leftSame(v:Int):texEpochRecordLeftRead hg (c.tapeB v)=texEpochRecordLeftRead hg (base.tapeB v):=
    (wLeftSame v).trans ((normalized v).2.2.2.2.1)
  have laterGuide(v:Int)(j:Fin (k+1))(h:W≤v):texEpochLaneGuideRead D hg (c.tapeB v) j=texEpochLaneGuideRead D hg (base.tapeB v) j:=by
    have ne:v≠D0+Int.ofNat (4*L):=by omega
    have eq:c.tapeB v=mid.tapeB v:=wOff v ne
    rw [eq]
    exact sameGuide v j
  have trailSame(lane:Fin k)(v:Int):texEpochLaneGuideRead D hg (c.tapeB v) lane.castSucc=texEpochLaneGuideRead D hg (base.tapeB v) lane.castSucc:=by
    have ne:lane.castSucc≠Fin.last k:=by
      intro eq
      have h:=congrArg Fin.val eq
      change lane.val=k at h
      exact (Nat.ne_of_lt lane.isLt) h
    exact (wOther v lane.castSucc ne).trans (sameGuide v lane.castSucc)
  have sourceW(i:Nat)(hi:i≤6*m):c.tapeB (W+Int.ofNat i)=base.tapeB (W+Int.ofNat i):=by
    have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
    have first:c.tapeB (W+Int.ofNat i)=mid.tapeB (W+Int.ofNat i):=wOff _ (by omega)
    have second:mid.tapeB (W+Int.ofNat i)=base.tapeB (W+Int.ofNat i):=by
      apply resetOutside
      intro d hd eq
      have dl:(0:Int)≤Int.ofNat d:=Int.ofNat_le.mpr (Nat.zero_le _)
      have il:Int.ofNat i≤Int.ofNat (6*m):=Int.ofNat_le.mpr hi
      omega
    exact first.trans second
  have chartNow:TexActualMovingPostParentLowChartMaterial A1 slots K m
      (fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))) c:=by
    intro i hi t ht
    change rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)
    rw [aSame]
    exact chart i hi t ht
  have result:=texActualAllMovingWritebackMeasuredMaterialFromLowChart (b:=TexFixedArithRaw b) hk h0 hN hw ha hA hp hd hh hr hg D E reverse c rfl A1 D0 W trail L K m slots n
    mp Kp stopLive aAt bAt layout
    (fun lane=>by
      have nn:(0:Int)≤Int.ofNat (8*m+1+lane.val):=Int.ofNat_le.mpr (Nat.zero_le _)
      exact (laterGuide _ (Fin.last k) (by omega)).trans (signRead lane))
    (by rw [aSame]; exact firstShort) counts countLe chartNow
    (by rw [aSame]; exact flags) (by rw [aSame]; exact short) (by rw [aSame]; exact valid)
    (by rw [aSame]; exact cap) (by rw [aSame]; exact home)
    (fun lane v lo hi=>(leftSame v).trans (wLeft lane v lo hi))
    (fun v lo hi=>(leftSame v).trans (sLeft v lo hi))
    (fun v lo hi=>(laterGuide v (Fin.last k) lo).trans (wWall v lo hi))
    wClear
    (fun lane v lo hi=>(trailSame lane v).trans (trailChart lane v lo hi))
    inside ownsA ownsB writesA writesB leaseA homeLease stageGrant leaseB grant
  obtain ⟨first,term,visited,aa,bb,em,rm,ext,outer,raw,prot,off,laneExterior⟩:=result
  refine ⟨first,term,visited,aa,bb,?_,?_,ext,outer,raw,prot,off,?_⟩
  · intro lane i hi t ht
    exact (em lane i hi t ht).trans (congrArg (fun w:Fin (TexActualSuccessShiftA p a)=>
      ((texEpochIncomingSlotDatum hp E w lane).1,false)) (congrFun aSame _))
  · intro lane i hi
    exact (rm lane i hi).trans (congrArg (fun w=>word w lane) (sourceW i hi))
  · intro lane z lo away
    have prior:mid.tapeB z=base.tapeB z:=by
      apply resetOutside
      intro i hi eq
      have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have rawWall:stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (mid.tapeB z):=wRaw z
    have sameWord:word (c.tapeB z) lane=word (base.tapeB z) lane:=by
      change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) lane=
        texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (base.tapeB z)) lane
      rw [rawWall,prior]
    exact (laneExterior lane z away).trans sameWord

end TwoTapes.Physical.Preparation
