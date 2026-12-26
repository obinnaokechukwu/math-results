module
public import WindowTexActualFirstDecisionMountedAtCostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveNavHomeAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    (epochStart price row s K : Nat) (_positive : 0<s) (_Kroom : 8≤K) (A1 Bp : Int)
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
    (referenceA:Int→Fin (2*TexSelectedAllocatorFullA p a))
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
    (∀ w j,(read w j,marked w j)=texActualSelectedRecordColumnMaterial hp hd hr hg E w j) →
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    (∀ i≤4*L,texEpochRecordLeftRead hg (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (pack.cue.tapeB (Dp+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ j<2^scale,∀ t<K*m,rulerLowBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0)) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    (∀ i<2^scale,∀ t<K*m,rulerLowBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA (A1+Int.ofNat (i*(K*m)+t)))))=decide (t=0)) →
    (∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z)))) →
    (∀ z,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (after.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (referenceA z)))) ∧
    (∀z,A1≤z→z<A1+Int.ofNat (K*L)→texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (after.tapeA z)=decide (z=A1)) :=by
  intro L _e m _scale _Dp _W _H _Bc _B0 _ALo _A2 _gr _lanePaid ready _pPaid _rPaid _readyPaid _d _decisionPaid after _qAt _sign _used
    _factor _markedFactor _dChart _low _right _referenceLow cueLow
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have _afterB:=actual.2.2.2.2.1
  have afterNav:=actual.2.2.2.2.2.2.2.1
  have _afterExterior:=actual.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_inv,moving,_finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  let localOut:=phaseSpliceView (texActualR6LaneEntryMaterial k) prefixOut
  have toA:ready.tapeA=localOut.tapeA:=readyA.trans aEcho
  have _toB:ready.tapeB=localOut.tapeB:=readyB.trans bEcho
  have navHeld (z:Int):texActualMovingStageNavReadMaterial hN hw ha hA hp (after.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z):=by
    rw [afterNav,toA]
    exact moving.1 z
  refine ⟨?_,?_⟩
  · intro z
    rw [navHeld z]
    exact cueLow z
  · intro z lo hi
    let i:=(z-A1).toNat
    have cast:Int.ofNat i=z-A1:=Int.toNat_of_nonneg (by omega)
    have ih:i<K*L:=Int.ofNat_lt.mp (by change Int.ofNat i<Int.ofNat (K*L); rw [cast]; omega)
    have atI:z=A1+Int.ofNat i:=by rw [cast]; omega
    have eqI:z=A1 ↔ i=0:=by
      rw [atI]
      exact ⟨fun h=>Int.ofNat_inj.mp (Int.add_left_cancel (h.trans (Int.add_zero A1).symm)),fun h=>by rw [h]; simp⟩
    unfold texActualRetainedOriginReadMaterial
    rw [navHeld z]
    change texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (pack.cue.tapeA z))=decide (z=A1)
    rw [pack.cueNav]
    have cell:pack.reset.tapeA z=pack.reset.tapeA (A1+Int.ofNat i):=congrArg pack.reset.tapeA atI
    rw [cell]
    change texActualRetainedOriginReadMaterial ha0 hN hw ha hA hp (pack.reset.tapeA (A1+Int.ofNat i))=decide (z=A1)
    by_cases small:i<K*m
    · exact ((pack.resetChart i small).2).trans (decide_eq_decide.mpr eqI.symm)
    · have beyond:A1+Int.ofNat (K*m)≤A1+Int.ofNat i:=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
      rw [pack.resetExteriorA _ (Or.inr beyond)]
      exact (pack.startupOrigin i ih).trans (decide_eq_decide.mpr eqI.symm)

end TwoTapes.Physical.Preparation
