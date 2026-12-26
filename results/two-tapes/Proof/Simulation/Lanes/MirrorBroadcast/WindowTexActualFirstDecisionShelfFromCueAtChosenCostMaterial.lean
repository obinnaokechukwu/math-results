module
public import WindowTexActualFirstDecisionMountedAtCostMaterial
public import WindowTexActualFirstCounterWriteKeepsWholeWindowMaterial
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionShelfFromCueAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    (epochStart price row s K : Nat) (positive : 0<s) (_Kroom : 8≤K) (A1 Bp : Int)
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
    (_binding : TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E pack.reset pack.cue s (k+10) Bp)
    (target:Fin q) (cost:Fin k→Nat)
    (actual:TexActualFirstDecisionMountedAtCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode readyMode
      ownsA ownsB writesA writesB pack target cost):
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let H:=W+Int.ofNat (6*m)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let _B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let _A2:=A1+Int.ofNat (K*m)
    let gr:=texEpochRecordGuidePos hg
    let lanePaid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let ready:=run S pack.cue lanePaid
    let pPaid:=(5*m+1)+1+((Bc-1)-H).toNat+1+1
    let rPaid:=((Bc-2)-H).toNat+1+1
    let readyPaid:=pPaid+3*m+(4*m+2+4*m+1)+rPaid
    let d:=((Bc-1)-H).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+scale
    let decisionPaid:=1+d+rPaid
    let after:=run S ready (readyPaid+decisionPaid)
    let qAt:=fun l:Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    let _sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
    let _used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
    ∀i<s,texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld gr (after.tapeB (Bp+Int.ofNat i)))=
      texRefinedActualShortShelfObservation hb hp hB hd hr (stationarySlotOld gr (pack.cue.tapeB (Bp+Int.ofNat i))) :=by
  intro L _e m _scale Dp W _H _Bc _B0 ALo _A2 gr _lanePaid ready _pPaid _rPaid _readyPaid _d _decisionPaid after _qAt _sign _used
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have afterB:=actual.2.2.2.2.1
  have _afterNav:=actual.2.2.2.2.2.2.2.1
  have _afterExterior:=actual.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_inv,_moving,finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  let localOut:=phaseSpliceView (texActualR6LaneEntryMaterial k) prefixOut
  have _toA:ready.tapeA=localOut.tapeA:=readyA.trans aEcho
  have toB:ready.tapeB=localOut.tapeB:=readyB.trans bEcho
  have gap:=texActualEnlargedFirstCounterBeyondAllWindowSignCellsMaterial s k positive Bp
  intro i hi
  have low: Bp+Int.ofNat i<ALo:=by
    have below:Dp+Int.ofNat (4*L+1)=W:=rfl
    have step:Bp+Int.ofNat i<Dp:=Int.add_lt_add_left (Int.ofNat_lt.mpr hi) _
    have a:Dp≤W:=by rw [←below]; exact Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have b:W≤W+Int.ofNat (8*m+k):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    exact ((step.trans_le a).trans_le b).trans gap
  have eq:after.tapeB (Bp+Int.ofNat i)=ready.tapeB (Bp+Int.ofNat i):=by
    rw [afterB]
    unfold overwrite
    rw [ite_eq_right (ne_of_lt low)]
  let z:=Bp+Int.ofNat i
  have f:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (ready.tapeB z))=
    texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (pack.cue.tapeB z)):=by
    rw [toB]
    exact finalRaw z
  have factor:=texActualMirrorRawShortShelfHeaderFactorMaterial hg hb hp hB hd hh hr (ready.tapeB z) (pack.cue.tapeB z) f
  rw [eq]
  unfold texRefinedActualShortShelfObservation
  rw [factor.2.1]

end TwoTapes.Physical.Preparation
