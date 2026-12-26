module
public import WindowTexActualInitialLaneFrontReceiptMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Build the named actual front receipt on one true reached lane input. All measured phase cut fields and exact physical chart transport originate in already native concrete selected banks; actual deterministic intermediate configurations are projections of the fixed trace descriptor, not supplied as additional evidence. -/
theorem texActualInitialLaneFrontProducerMaterial {p a b k g r : Nat}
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
    (K N m L q0 : Nat) (mp : 0<m) (Kroom : 8≤K) (scale : L=(N+2)*m)
    (qCap : q0≤4*L) (layout : Bc=Dp+Int.ofNat (4*L+1+(k+10+2)*m))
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
    let reach:=texActualFirstOrderReachMirrorTableMaterial (b:=TexFixedArithFullB p b) G hg low
    let reachPaid:=m+(Bc-2-orderOut.headB).toNat+1
    let reflect:=texActualSelectedFirstReflect36TableMaterial h0 hN hw ha hA hg hb hp hB hd hh hr E lane filler
    let reflectPaid:=20*m+K*m+3
    let prefB:=texActualSelectedBroadcastMirrorPrefixMaterial hg hp hd hh hr E lane
    let highB:=fun w=>rulerHighBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let lowB:=fun w=>rulerLowBit (texActualFirstReflectShortBReadMaterial hg hb hp hB hd hr w)
    let broadcast:=texActualSelectedBroadcast10TableMaterial h0 hN hw ha hA hp E lane prefB highB lowB
    let broadcastPaid:=N*(K*m+m+3)+1+((N+1)*(K*m)+1+K*m+1)
    let F : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨order,c,orderPaid,reach,reachPaid,reflect,reflectPaid,broadcast,broadcastPaid⟩
    TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F
      A1 Dp Bc B0 K N m L q0 used ownsA ownsB := by
  intro p0 used gr data returned enter usedFit charts order orderPaid orderOut low reach reachPaid reflect reflectPaid
    prefB highB lowB broadcast broadcastPaid F
  obtain ⟨early,hit,orderClock,orderVisits,reachCut,reachClock,reflectCut,reflectClock,broadcastCut,broadcastClock,
    bA,bB,bEcho,bInk,bFlags,bNav,bExterior,bOther,oProtected,oOther,rCap,rRaw,rExterior,rGuide,rOther,rBExterior,rBShort⟩:=
    texActualSelectedAnyLaneThroughBroadcastMaterial h0 hN hw ha hA hp hb hB hd hh hr G hg E lane filler c entry
      A1 Dp Bc B0 atA1 atDp K N m L q0 (k+10) mp Kroom scale qCap layout room shortHigh firstShort firstHigh origin
      whole sentinel unique bShort ownsA ownsB writesA writesB parentA station corridor deposit usedFit charts
  have bPose : F.broadcasted.headA=A1+Int.ofNat (K*m) := bA
  have bExt (z : Int) (away : ∀ j<N,∀ i<m,z≠A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)) :
      F.broadcasted.tapeA z=F.reflected.tapeA z := by
    apply bExterior z
    have h : ∀ j<N,∀ i<m,z≠F.broadcasted.headA+Int.ofNat (j*(K*m)+i) := by rw [bPose]; exact away
    exact h
  obtain ⟨rOrigin,rFirst,rWhole,bShortNow,bCapNow,bOrigin,bFirst,bWhole⟩:=texActualInitialLaneBroadcastAChartCustodyMaterial
    h0 hN hw ha hA hp A1 K m N mp Kroom c.tapeA F.ordered.tapeA F.reflected.tapeA F.broadcasted.tapeA
      firstShort sentinel whole origin firstHigh oProtected rRaw rExterior rCap bNav bExt
  exact ⟨early,hit,orderClock,orderVisits,reachCut,reachClock,reflectCut,reflectClock,broadcastCut,broadcastClock,
    bA,bB,bEcho,bInk,bFlags,bNav,bExterior,bOther,oProtected,oOther,rCap,rRaw,rExterior,rGuide,rOther,rBExterior,rBShort,
    rOrigin,rFirst,rWhole,bShortNow,bCapNow,bOrigin,bFirst,bWhole⟩

end TwoTapes.Physical.Preparation
