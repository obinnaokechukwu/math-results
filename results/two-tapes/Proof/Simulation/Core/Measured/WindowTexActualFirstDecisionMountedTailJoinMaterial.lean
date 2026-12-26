module
public import WindowTexActualFirstDecisionMountedAtCostMaterial
public import WindowTexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The true local chosen cost and actual mounted tail rows/quiet Work
compose the same actual first-decision receipt. Abstract S/P avoids
forcing the whole selected table in the endpoint construction. -/
theorem texActualFirstDecisionMountedAtCostOfActualTailMaterial {q a b p h k g u v:Nat}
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
    (epochStart price row s K : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q) (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB)
    (target:Fin q) (cost:Fin k→Nat) :
    let blocks:=k+10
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
    let _A2:=A1+Int.ofNat (K*m)
    let H:=W0+Int.ofNat (6*m)
    let gr:=texEpochRecordGuidePos hg
    let _F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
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
    let prep:=texActualR6ConcreteFirstCounterMovingPreparationBanksMaterial hk hN hw ha hA h0 hc hb hp hB hd hh hr hg D E filler
    let y:=run prep.ready (phaseSpliceView (0:Fin 28) ready) readyPaid
    let z:=run prep.decision (phaseSpliceView (0:Fin 20) y) decisionPaid
    TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P source coins epochStart price row s K A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode ownsA ownsB writesA writesB pack cost →
    out.state=target → out.tapeA=z.tapeA → out.tapeB=z.tapeB → out.headA=z.headA → out.headB=z.headB →
    (∀ t≤tailPaid,Work t (afterWrap ready)=some (afterWrap (run S ready t),texTwoTapeOriginalQuietReports (run S ready) pack.cur pack.ord 0 t)) →
    (∀ t≤tailPaid,ownsA (run S ready t).headA∧ownsB (run S ready t).headB) →
    TexActualFirstDecisionMountedAtCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft
      returned cueMode readyMode ownsA ownsB writesA writesB pack target cost :=by
  intro blocks A BSize L e m scale Dp W0 Bc ALo A2 H gr F Work lanePaid ready pPaid rPaid readyPaid d decisionPaid tailPaid out afterWrap prep y z
    fields outMode outA outB headA headB tailWork tailVisits
  unfold TexActualSelectedFirstCuePacketCorrectedReadyDecisionLocalCostMaterial at fields
  have costReceipt:=fields.1
  have localRun:=fields.2.2.2.2.2.2.2.2
  have afterA:out.headA=A2:=headA.trans localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have afterB:out.headB=H:=headB.trans localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have physicalWrite:out.tapeB=overwrite ready.tapeB ALo (F.put (ready.tapeB ALo) true):=outB.trans (localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans localRun.2.2.2.2.1)
  have tailFence (t:Nat)(ht:t≤tailPaid)(z:_)(rs:_)(h:Work t (afterWrap ready)=some (z,rs)):
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1):=by
    have eq:afterWrap (run S ready t)=z:=congrArg Prod.fst (Option.some.inj ((tailWork t ht).symm.trans h))
    rw [←eq]
    exact tailVisits t ht
  let oldRows:=pack.allReports++texTwoTapeOriginalQuietReports (run S pack.cue) pack.cur pack.ord 0 lanePaid
  have full:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins (pack.paid+lanePaid) tailPaid
    start (afterWrap ready) (afterWrap out) oldRows
    (texTwoTapeOriginalQuietReports (run S ready) pack.cur pack.ord 0 tailPaid)
    (fun z=>ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))
    (costReceipt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (tailWork tailPaid le_rfl) (costReceipt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) tailFence
  unfold TexActualFirstDecisionMountedAtCostMaterial
  dsimp only
  refine ⟨costReceipt,outMode,afterA,afterB,physicalWrite,?_,?_,?_,?_,?_,?_,?_,localRun.2.2.2.2.2.2.2.2.2.2.1,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,full.1,full.2⟩
  · rw [outA,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.1
  · rw [outA,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.1
  · rw [outA,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.2.1
  · rw [outA,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.2.2.1
  · rw [outA,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.2.2.2.1
  · rw [outB,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [outB,localRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact localRun.2.2.2.2.2.2.2.2.2.2.2.2.1

end TwoTapes.Physical.Preparation
