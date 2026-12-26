module
public import WindowTexActualFirstDecisionMountedResultMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Named actual same chosen parent packet continuation result: no newly presumed physical data. This exact result only records one measured cost and the joined Work. -/
def TexActualFirstDecisionMountedAtCostMaterial {q a b p h k g u v:Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q) (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (target:Fin q) (cost:Fin k→Nat) : Prop :=
    let A:=2*TexSelectedAllocatorFullA p a
    let BSize:=TexEpochRecordGuideSize h*TexFixedArithFullB p b
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W0:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let A2:=A1+Int.ofNat (K*m)
    let H:=W0+Int.ofNat (6*m)
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let ready:=run S pack.cue lanePaid
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+d+rPaid
    let tailPaid:=readyPaid+decisionPaid
    let out:=run S ready tailPaid
    let afterWrap (z:Configuration q A BSize):=texActualNonrootPhysicalWrap (u:=u) z pack.virt pack.ord pack.co pack.cur pack.lat
    let oldRows:=pack.allReports++texTwoTapeOriginalQuietReports (run S pack.cue) pack.cur pack.ord 0 lanePaid
    let rows:=oldRows++texTwoTapeOriginalQuietReports (run S ready) pack.cur pack.ord 0 tailPaid
    let actualPaid:=pack.paid+lanePaid+tailPaid
    TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft
      returned cueMode readyMode ownsA ownsB writesA writesB pack cost ∧
    out.state=target ∧
    out.headA=A2 ∧ out.headB=H ∧
    out.tapeB=overwrite ready.tapeB ALo (F.put (ready.tapeB ALo) true) ∧
    (∀ i<m,let w:=out.tapeA (A2+Int.ofNat i);rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0)∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m)) ∧
    (∀ i≤4*m,texEpochSlotOneWindowCap (out.tapeA (A2+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (out.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (ready.tapeA z)) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (out.tapeA z) j=texEpochIncomingSlotDatum hp E (ready.tapeA z) j) ∧
    (∀ z,(∀ i≤4*m,z≠A2+Int.ofNat i) → out.tapeA z=ready.tapeA z) ∧
    (∀ i<scale,let w:=out.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=scale)) ∧
    texSlotCounterValue scale (fun i=>F.digit (out.tapeB (ALo+Int.ofNat i)))=1 ∧
    readyPaid≤(2*blocks+16)*m ∧ decisionPaid≤(2*blocks+3)*m ∧
    Work actualPaid start=some (afterWrap out,rows) ∧
    (∀ t≤actualPaid,∀ z rs,Work t start=some (z,rs)→ ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))

theorem texActualFirstDecisionMountedResultOfAtCostMaterial {q a b p h k g u v:Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b)))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q) (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (target:Fin q) (cost:Fin k→Nat)
    (actual:TexActualFirstDecisionMountedAtCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode ownsA ownsB writesA writesB pack target cost) :
    TexActualFirstDecisionMountedResultMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode ownsA ownsB writesA writesB pack target :=by
  exact ⟨cost,actual⟩

end TwoTapes.Physical.Preparation
