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
theorem texActualSelectedAnyLaneReflectRawControlFromEntryMaterial {p a b k g r : Nat}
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
    ∀ z,@texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld gr (reflectOut.tapeB z))=
      @texEpochMirrorRawControl p (TexFixedArithRaw b) hp hd hh hr (stationarySlotOld gr (c.tapeB z)) := by
  intro p0 used gr data returned enter usedFit charts order orderPaid orderOut low reach reachSeed reachPaid mirrorOut
    reflect reflectSeed reflectPaid reflectOut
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
  obtain ⟨reflectCut,reflectClock,refA,refB,refInk,refCap,refRawA,refExtA,refRawB,refGuide,refOther,refExterior⟩:=
    texActualSelectedAnyLaneReflectAtReachedMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
      orderOut rc c.tapeA A1 Bc B0 K L m used mp fit usedFit Kroom rcPose shortHigh
      (fun i h=>(firstShort i h).1) smallOrigin firstHigh keep inkChart realBShort ownsA ownsB writesA writesB parentA deposit twice
  intro z
  have eq : orderOut.tapeB=c.tapeB := orderEcho orderPaid
  rw [←eq]
  exact refRawB z

end TwoTapes.Physical.Preparation
