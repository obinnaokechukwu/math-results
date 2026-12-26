module
public import WindowTexActualFirstMovingLiveHistoryFieldsMaterial
public import WindowTexActualFirstDecisionPhysicalInputFromAtCostMaterial
public import WindowTexActualFirstDecisionLiveNavHomeAtChosenCostMaterial
public import WindowTexActualFirstDecisionLiveShortCapAtChosenCostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveAFieldsAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    (epochStart price row s K : Nat) (positive : 0<s) (Kroom : 8≤K) (A1 Bp : Int)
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
    (binding : TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E pack.reset pack.cue s (k+10) Bp)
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
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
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
    let sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
    let used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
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
    TexActualFirstMovingLiveAFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler target A1 Bp Dp W Bc B0 ALo K L m scale e logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after :=by
  intro L e m scale Dp W H Bc B0 ALo A2 gr lanePaid ready pPaid rPaid readyPaid d decisionPaid after qAt sign used
    factor markedFactor dChart low right referenceLow cueLow
  have physical:=texActualFirstDecisionPhysicalInputFromAtCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding target cost actual factor markedFactor dChart low right
  have anav:=texActualFirstDecisionLiveNavHomeAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  have ashort:=texActualFirstDecisionLiveShortCapAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  exact ⟨⟨fun _=>3*m,physical.1⟩,physical.2,referenceLow,anav.1,ashort.1,ashort.2.1,anav.2,ashort.2.2⟩

end TwoTapes.Physical.Preparation
