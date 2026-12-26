module
public import WindowTexActualSelectedFirstCuePacketInitialAChartsMaterial
public import WindowTexActualSelectedFirstCuePacketInitialBChartsMaterial
public import WindowTexActualInitialLaneInvariantMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual cue-only local all-lane invariant at genuine original first comparator entry. Exact current already-native physical A/B chart adaptations, one true prior child and independent physical D record end. No future lane assumption. -/
theorem texActualSelectedFirstCuePacketAllLaneInvariantMaterial {q a b p h k g u v : Nat}
    (hp : 0<p) (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg : 0<h) (D : (Fin (k+1)→Bool)≃Fin h)
    (E : Fin p≃(Fin k→Fin g×Bool)) (hk : 0<k) (lane : Fin k) (filler : Fin g)
    (S : Table q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (epochStart price row s K blocks : Nat) (positive : 0<s) (Kroom : 8≤K) (blocksEq : blocks=k+10) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode : Fin q)
    (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB) :
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let _W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    (∀ i≤4*L,texEpochRecordLeftRead hg (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))=
        (if i=4*L then (1:Fin 2) else 0)) →
    let scale:=texShortScale s
    let N:=2^scale-2
    let localSeed:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
    TexActualInitialLaneInvariantMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler A1 Dp Bc B0 K N m L qAt
      pack.cue.tapeB 0 localSeed ∧
    (∀ l,qAt l≤4*L ∧ texActualInitialLaneUsedMaterial L (qAt l)≤m) ∧
    (∀ i≤4*L,decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L)) :=by
  intro L e m Dp W Bc B0 qAt markedFactor binding dChart scale N localSeed
  have a:=texActualSelectedFirstCuePacketInitialAChartsMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler S P
    source coins epochStart price row s K blocks positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
    ownsA ownsB writesA writesB pack
  obtain ⟨short,origin,firstHigh,whole,sentinel⟩:=a
  have b:=texActualSelectedFirstCuePacketInitialBChartsMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P
    source coins epochStart price row s K blocks positive Kroom blocksEq A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
    ownsA ownsB writesA writesB pack markedFactor binding
  obtain ⟨poseA,poseB,qFit,future,mirror,wLeft,wHigh,bShort⟩:=b
  have inv:=texActualInitialLaneInvariantInitialMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler
    A1 Dp Bc B0 K N m L qAt hk localSeed rfl poseA poseB short origin firstHigh whole sentinel
    (fun i hi=>(dChart i hi).1) wLeft wHigh mirror bShort future
  have stationEnd (i : Nat) (hi : i≤4*L) : decide (stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))))))=(1:Fin 2))=decide (i=4*L) :=by
    have eq : stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))))))=(if i=4*L then (1:Fin 2) else 0):=(dChart i hi).2
    rw [eq]
    by_cases yes : i=4*L
    · simp only [ite_eq_left yes,decide_eq_true yes]
      decide
    · simp only [ite_eq_right yes,decide_eq_false yes]
      decide
  exact ⟨inv,qFit,stationEnd⟩

end TwoTapes.Physical.Preparation
