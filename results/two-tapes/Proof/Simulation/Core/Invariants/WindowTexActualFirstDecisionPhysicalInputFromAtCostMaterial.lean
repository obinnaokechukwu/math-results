module
public import WindowTexActualMovingPhysicalInputMaterial
public import WindowTexActualFirstDecisionMountedAtCostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual first decision creates the exact live moving induction inlet, with genuine future physical incoming strips. It consumes the single already chosen actual measured cost receipt, not an additional run. -/
theorem texActualFirstDecisionPhysicalInputFromAtCostMaterial {q a b p h k g u v:Nat}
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
    let A2:=A1+Int.ofNat (K*m)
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
    TexActualMovingPhysicalInputMaterial hp hN hw ha hA h0 hc hb hB hd hh hr hg D E target (decide (1+1<2^scale))
      A2 W Bc B0 ALo m scale e 1 pack.logicalOut (fun _=>3*m) used pack.logicalOut.head sign after ∧
    TexActualMovingFutureIncomingMaterial hp E A1 K m (2^scale) 1 pack.logicalOut.head sign used filler pack.logicalOut after.tapeA :=by
  intro L e m scale Dp W H Bc B0 ALo A2 gr lanePaid ready pPaid rPaid readyPaid d decisionPaid after qAt sign used
    factor markedFactor dChart low right
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have mode:=actual.2.1
  have atA:=actual.2.2.1
  have atB:=actual.2.2.2.1
  have afterB:=actual.2.2.2.2.1
  have shortA:=actual.2.2.2.2.2.1
  have capA:=actual.2.2.2.2.2.2.1
  have navHeld:=actual.2.2.2.2.2.2.2.1
  have datumHeld:=actual.2.2.2.2.2.2.2.2.1
  have arith:=actual.2.2.2.2.2.2.2.2.2.2.1
  have index:=actual.2.2.2.2.2.2.2.2.2.2.2.1
  have charts:=texActualFirstDecisionMovingInletFullFutureInvariantMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding cost receipt after factor markedFactor dChart low right afterB navHeld datumHeld
  obtain ⟨usedBound,valid,window,signs,navLow,left,wall,reserved,outside,_rightWall,header,shortB,savedClean,wholeRight,_suffix,future⟩:=charts
  have headBound(_l:Fin k):2*m≤3*m∧3*m≤4*m:=by omega
  have headValue(l:Fin k):texActualOrientedWindowColumnMaterial (pack.logicalOut.head l) m (sign l) (3*m)=pack.logicalOut.head l:=by
    unfold texActualOrientedWindowColumnMaterial
    cases sign l <;> simp
  have ordinaryValid (h:decide (1+1<2^scale)=true):∀ l:Fin k,∀ i<m,
      (texEpochIncomingSlotDatum hp E (after.tapeA (A2+Int.ofNat i)) l).2=decide (i<used l):=by
    have cap:1+1<2^scale:=of_decide_eq_true h
    exact valid (show 0<2^scale-2 from Nat.sub_pos_of_lt cap)
  exact ⟨⟨mode,atA,atB,usedBound,headBound,headValue,ordinaryValid,window,signs,shortA,navLow,capA,left,wall,reserved,outside,
    wholeRight,header,(fun _=>savedClean),shortB,arith,index⟩,future⟩

end TwoTapes.Physical.Preparation
