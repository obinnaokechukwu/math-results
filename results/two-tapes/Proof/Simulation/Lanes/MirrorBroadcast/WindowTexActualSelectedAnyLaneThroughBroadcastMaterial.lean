module
public import WindowTexActualSelectedAnyLaneOrderMeasuredMaterial
public import WindowTexActualSelectedAnyLaneReachMirrorMaterial
public import WindowTexActualSelectedAnyLaneReflectAtReachedMaterial
public import WindowTexActualEnlargedAnyLaneBroadcastAtReachedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine local selected lane through its comparator, mirror reach,
reflection and broadcast. The current physical entry charts are the
actual induction invariant; the linked reached tapes and clocks of
all four local cuts are explicitly defined by the same bank runs.
No successor configuration, reflected ink or branch is supplied. -/
theorem texActualSelectedAnyLaneThroughBroadcastMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (c : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (entry : c.state=0) (A1 Dp Bc B0 : Int) (atA1 : c.headA=A1) (atDp : c.headB=Dp)
    (K N m L q0 blocks : Nat) (mp : 0<m) (Kroom : 8≤K) (scale : L=(N+2)*m)
    (qCap : q0≤4*L) (layout : Bc=Dp+Int.ofNat (4*L+1+(blocks+2)*m))
    (room : Dp+Int.ofNat (4*L)<Bc-2) (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (firstShort : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (c.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (firstHigh : ∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (A1+Int.ofNat i))))=decide (i+1=K*m))
    (origin : ∀ i≤(N+1)*(K*m),texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (c.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (unique : ∀ z,Dp≤z→z≤Bc-2 → texEpochMirrorHighMarker G hg (c.tapeB z)=decide (z=Bc-2))
    (bShort : ∀ i<m,let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (c.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (station : ∀ i≤4*L,ownsB (Dp+Int.ofNat i))
    (corridor : ∀ z,Dp≤z→z≤Bc-2→ ownsB z)
    (deposit : ∀ i<m,ownsB (B0+Int.ofNat i)∧writesB (B0+Int.ofNat i)) :
    let p0:=2*L
    let used:=if q0<p0 then p0-q0 else q0-p0
    let gr:=texEpochRecordGuidePos hg
    let data:=texActualFirstReturnBDataMaterial hp hd hh hr gr
    let returned:=fun w=>(E (data w) lane).2
    let enter:=fun w=>texEpochLaneGuideRead G hg w lane.castSucc
    used≤m →
    (∀ i≤max p0 q0,enter (c.tapeB (Dp+Int.ofNat i))=decide (i=p0) ∧
      returned (c.tapeB (Dp+Int.ofNat i))=decide (i=q0)) →
    let order:=texActualSelectedAllLaneOrderMaterial G hg hp ha hA hd hh hr E lane
    let orderPaid:=max p0 q0+1+(if p0<q0 then q0-p0+1 else 0)+m
    let orderOut:=run order c orderPaid
    let low:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
    let reach:=texActualFirstOrderReachMirrorTableMaterial G hg low
    let reachSeed:=phaseSpliceView (0:Fin 4) orderOut
    let reachPaid:=m+(Bc-2-orderOut.headB).toNat+1
    let mirrorOut:=run reach reachSeed reachPaid
    let reflect:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let reflectSeed:=phaseSpliceView (0:Fin 36) mirrorOut
    let reflectPaid:=20*m+K*m+3
    let reflectOut:=run reflect reflectSeed reflectPaid
    let prefB:=texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane
    let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let broadcast:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    let broadcastSeed:=phaseSpliceView (0:Fin 10) reflectOut
    let broadcastPaid:=N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)
    let out:=run broadcast broadcastSeed broadcastPaid
    (∀ t<orderPaid,(run order c t).state≠8∧(run order c t).state≠10∧(run order c t).state≠12) ∧
    orderOut.state=(if p0=q0 then (8:Fin 13) else if p0<q0 then 10 else 12) ∧ orderPaid≤8*L ∧
    (∀ t≤orderPaid,ownsA (run order c t).headA∧ownsB (run order c t).headB) ∧
    TexEpochMeasuredBankCut reach reachSeed reachPaid 3 ownsA ownsB ∧ reachPaid≤(blocks+7)*L ∧
    TexEpochMeasuredBankCut reflect reflectSeed reflectPaid 35 ownsA ownsB ∧ reflectPaid≤(K+12)*L ∧
    TexEpochMeasuredBankCut broadcast broadcastSeed broadcastPaid 9 ownsA ownsB ∧ broadcastPaid≤(2*K+4)*L ∧
    out.headA=A1+Int.ofNat (K*m) ∧ out.headB=Bc-2 ∧ out.tapeB=reflectOut.tapeB ∧
    (∀ j<N,∀ i<m,let w:=out.tapeA (out.headA+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
          (reflectOut.tapeA (out.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (out.tapeA (out.headA+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reflectOut.tapeA z)) ∧
    (∀ z,(∀ j<N,∀ i<m,z≠out.headA+Int.ofNat (j*(K*m)+i)) → out.tapeA z=reflectOut.tapeA z) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (out.tapeA z) j=texEpochIncomingSlotDatum hp E (reflectOut.tapeA z) j) ∧
    (∀ z,texEpochIncomingSlotProtected hp (orderOut.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (orderOut.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (reflectOut.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (reflectOut.tapeA z)=stationarySlotOld (by decide : 0<2) (orderOut.tapeA z)) ∧
    (∀ z,(∀ i≤6*m,z≠A1+Int.ofNat i)→ reflectOut.tapeA z=orderOut.tapeA z) ∧
    (∀ z,stationarySlotPayload gr (reflectOut.tapeB z)=stationarySlotPayload gr (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,@texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld gr (reflectOut.tapeB z)) j=
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld gr (c.tapeB z)) j) ∧
    (∀ z,(∀ i<m,z≠B0+Int.ofNat i)→ reflectOut.tapeB z=c.tapeB z) ∧
    (∀ i<m,let w:=out.tapeB (B0+Int.ofNat (m-1-i))
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m)) := by
  intro p0 used gr data returned enter usedFit charts order orderPaid orderOut low reach reachSeed reachPaid mirrorOut
    reflect reflectSeed reflectPaid reflectOut prefB highB lowB broadcast broadcastSeed broadcastPaid out
  have twice : 2*m≤L := by rw [scale]; exact Nat.mul_le_mul_right m (by omega)
  have fit : m≤L := by omega
  have roomA : K*m<K*L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have mWidth : m≤K*m := by
    have h:=Nat.mul_le_mul_right m (show 1≤K by omega)
    simpa only [Nat.one_mul] using h
  have readA (i : Nat) (h : i<m) : ownsA (c.headA+Int.ofNat i) := by
    rw [atA1]
    exact (parentA i ((h.trans_le mWidth).trans roomA)).1
  have grantA (i : Nat) (h : i<m) : writesA (c.headA+Int.ofNat i) := by
    rw [atA1]
    exact (parentA i ((h.trans_le mWidth).trans roomA)).2
  have cap (i : Nat) (h : i<m) :
      (texActualFirstChildTemplateLensMaterial hp ha hA E lane).cap (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m) := by
    rw [atA1]
    exact (firstShort i h).2
  obtain ⟨early,hit,orderClock,aPose,bPose,template,orderVisits,orderProtected,orderEcho,orderOther,_,_⟩:=
    texActualSelectedAnyLaneOrderMeasuredMaterial G hg hp ha hA hd hh hr E lane c entry Dp atDp
      L m q0 mp fit qCap ownsA ownsB writesA usedFit charts cap readA station grantA
  have realA : orderOut.headA=A1+Int.ofNat (m-1) := aPose.trans (by rw [atA1])
  have keep (z : Int) : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp (orderOut.tapeA z)=
      texEpochIncomingSlotProtected hp (c.tapeA z) := orderProtected orderPaid z
  have inkChart (i : Nat) (h : i<m) : let F:=texActualFirstChildTemplateLensMaterial hp ha hA E lane
      let w:=orderOut.tapeA (A1+Int.ofNat i)
      F.pref w=decide (i<used) ∧ F.cap w=decide (i+1=m) := by rw [←atA1]; exact template i h
  have realUnique (z : Int) (lo : Dp≤z) (hi : z≤Bc-2) :
      texEpochMirrorHighMarker G hg (orderOut.tapeB z)=decide (z=Bc-2) := by
    have eq : orderOut.tapeB=c.tapeB := orderEcho orderPaid
    rw [eq]
    exact unique z lo hi
  have realBShort (i : Nat) (h : i<m) :
      let w:=texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr (orderOut.tapeB (B0+Int.ofNat (m-1-i)))
      rulerHighBit w=decide (i=0) ∧ rulerLowBit w=decide (i+1=m) := by
    rw [show orderOut.tapeB=c.tapeB from orderEcho orderPaid]
    exact bShort i h
  have smallOrigin (i : Nat) (h : i≤6*m) : texActualRetainedOriginReadMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    have w : 8*m≤K*m := Nat.mul_le_mul_right m Kroom
    have n : K*m≤(N+1)*(K*m) := by simpa using Nat.mul_le_mul_right (K*m) (show 1≤N+1 by omega)
    exact origin i (by omega)
  obtain ⟨reachCut,reachClock⟩:=texActualSelectedAnyLaneReachMirrorMaterial G hg hp ha hA orderOut c.tapeA
    A1 Dp Bc L m q0 blocks mp fit layout room qCap realA bPose realUnique
    (fun i h=>(firstShort i h).1) keep ownsA ownsB
    (fun i h=>(parentA i ((h.trans_le mWidth).trans roomA)).1) corridor
  let rc:=phaseSpliceView (0:Fin 2) mirrorOut
  have mirrorPose : mirrorOut=⟨3,orderOut.tapeA,orderOut.tapeB,A1,Bc-2⟩ := reachCut.2.1
  have rcPose : rc=⟨0,orderOut.tapeA,orderOut.tapeB,A1,Bc-2⟩ := by unfold rc; rw [mirrorPose]; rfl
  obtain ⟨reflectCut,reflectClock,refA,refB,refInk,refCap,refRawA,refExtA,_,refGuide,refOther,refExterior⟩:=
    texActualSelectedAnyLaneReflectAtReachedMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
      orderOut rc c.tapeA A1 Bc B0 K L m used mp fit usedFit Kroom rcPose shortHigh
      (fun i h=>(firstShort i h).1) smallOrigin firstHigh keep inkChart realBShort ownsA ownsB writesA writesB parentA deposit twice
  have refEq : reflectOut.headA=A1+Int.ofNat (K*m) := refA
  have refInk' : ∀ i<m,let w:=reflectOut.tapeB (B0+Int.ofNat (m-1-i))
      @texSharedWindowLaneWord p (TexFixedArithRaw b) k g hp hd hh hr E (stationarySlotOld gr w) lane=(filler,decide (i<used)) ∧
      rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i=0) ∧
      rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)=decide (i+1=m) := refInk
  obtain ⟨broadcastCut,broadcastClock,outA,outB,outTape,ink,flags,nav,ext,other⟩:=
    texActualEnlargedAnyLaneBroadcastAtReachedMaterial h0 hN hw ha hA hp E lane hg hb hB hd hh hr filler reflectOut
      A1 B0 K m used N L mp Kroom scale refA refB c.tapeA orderOut.tapeA orderOut.tapeA
      sentinel whole origin firstHigh keep rfl refRawA refExtA refInk' ownsA ownsB writesA parentA
      (fun i h=>(deposit i h).1)
  have outPose : out.headA=A1+Int.ofNat (K*m) := outA.trans refEq
  refine ⟨early,hit,orderClock,orderVisits,?_,reachClock,reflectCut,reflectClock,broadcastCut,broadcastClock,
    outPose,?_,outTape,?_,?_,?_,?_,other,keep,?_,refCap,refRawA,refExtA,?_,?_,?_,?_⟩
  · exact ⟨reachCut.1,congrArg Configuration.state reachCut.2.1,reachCut.2.2⟩
  · exact outB.trans (refB.trans shortHigh)
  · intro j hj i hi
    rw [outA]
    exact ink j hj i hi
  · intro j hj
    rw [outA]
    exact flags j hj
  · intro z
    exact (nav z).1
  · intro z outside
    apply ext z
    intro j hj i hi
    rw [←outA]
    exact outside j hj i hi
  · intro j ne z
    exact orderOther j ne orderPaid z
  · intro z
    have eq : orderOut.tapeB=c.tapeB := orderEcho orderPaid
    rw [←eq]
    exact refGuide z
  · intro j ne z
    have eq : orderOut.tapeB=c.tapeB := orderEcho orderPaid
    rw [←eq]
    exact refOther j ne z
  · intro z away
    have eq : orderOut.tapeB=c.tapeB := orderEcho orderPaid
    rw [←eq]
    exact refExterior z away
  · intro i h
    rw [outTape]
    exact (refInk' i h).2

end TwoTapes.Physical.Preparation
