module
public import WindowTexActualSelectedFirstCueParentPacketMaterial
public import WindowTexActualSelectedFirstCueLocalBindingMaterial
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualFirstReturnedLanePhysicalChartsMaterial
public import WindowTexActualFirstReflectShortBChartMaterial
public import WindowTexActualSelectedIncoming24TableMaterial
public import WindowTexLiteralAllocatorScaleCost
import Lean.Elab.Tactic.Omega
public import WindowTexActualFirstDecisionMountedAtCostMaterial
public import WindowTexActualSelectedFirstCuePacketMountedMirrorLeftAtChosenCostMaterial
public import WindowTexActualSelectedFirstCuePacketMirrorDigitsMaterial
public import WindowTexActualSelectedFirstCounterWriteProtectedObserversMaterial
public import WindowTexActualFirstCounterWriteKeepsWholeWindowMaterial
public import WindowTexActualFirstMovingLiveHistoryFieldsMaterial
public import WindowTexActualFirstDecisionLiveStationAtChosenCostMaterial
public import WindowTexActualFirstDecisionLiveAFieldsAtChosenCostMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual selected cue raw Bp guide chart on the right-hand moving
corridor. Every interior bit is carried from real reset input
through the exact measured cue observer and same-tape binding;
the right endpoint's physical bit is separately proved by the
actual caller-cell write/return custody, not inferred from code. -/
theorem texActualSelectedFirstCuePacketRawRightFullParentChartMaterial {q a b p h k g u v : Nat}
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
    let m:=2^texShortExponent s
    let Dp:=Bp+Int.ofNat s
    let _W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    ∀ z,Bp≤z → z≤Bc-1 → bp (pack.cue.tapeB z)=decide (z=Bp∨z=Bc-1) :=by
  subst blocks
  intro L m Dp W Bc bp binding exactRight
  let c:=phaseSpliceView (0:Fin 3) pack.reset
  have actual:=texActualSelectedEnlargedCue79FromInputReceiptMaterial hk D hg hp h0 hc hb hB ha0 hN hw ha hA hd hh hr E c rfl
    s (k+10) positive Kroom Bp logical pack.reached.tapeB ownsA ownsB writesA writesB pack.inputCue
  unfold TexActualSelectedFirstCueLocalBindingMaterial at binding
  obtain ⟨sameB,_,_,_⟩:=binding
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,heldB,_,_,_,_,_,_,_⟩:=actual
  obtain ⟨_,_,_,_,_,resetGuide,_,_,_,_,_,_,_⟩:=pack.inputCue
  intro z lo hi
  by_cases here : z=Bc-1
  · rw [here]
    change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=(1:Fin 2))=decide (Bc-1=Bp∨Bc-1=Bc-1)
    rw [exactRight]
    simp
  · have below : z≤Bc-2:=by omega
    have held : bp (pack.cue.tapeB z)=bp (pack.reset.tapeB z):=by
      rw [sameB]
      exact (heldB z).2.2
    have falseAt : bp (pack.reset.tapeB z)=decide (z=Bp):=resetGuide z lo below
    rw [held,falseAt]
    simp [here]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveCorridorAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    (∀z,W≤z→z≤Bc-2→texEpochRecordLeftRead hg (after.tapeB z)=decide (z=W)) ∧
    (∀z,Bp≤z→z≤Bc-2→
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (after.tapeB z)=(1:Fin 2))=decide (z=Bp)) ∧
    (∀l:Fin k,∀z,W+Int.ofNat (6*m)≤z→z≤Bc-2→texEpochLaneGuideRead D hg (after.tapeB z) l.castSucc=false) :=by
  intro _L _e m scale _Dp W _H Bc _B0 ALo _A2 gr _lanePaid ready _pPaid _rPaid _readyPaid _d _decisionPaid after _qAt _sign _used
    _factor markedFactor dChart _low right _referenceLow _cueLow
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have afterB:=actual.2.2.2.2.1
  have _afterNav:=actual.2.2.2.2.2.2.2.1
  have _afterExterior:=actual.2.2.2.2.2.2.2.2.2.1
  have mirrorDigits:=texActualSelectedFirstCuePacketMirrorDigitsMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode ownsA ownsB writesA writesB pack binding
  have mirrorLeft:=texActualSelectedFirstCuePacketMountedMirrorLeftAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack markedFactor binding dChart mirrorDigits cost receipt
  have cueHome:=texActualSelectedFirstCuePacketRawRightFullParentChartMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode ownsA ownsB writesA writesB pack binding right
  obtain ⟨_,_,_,inv,moving,finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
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
  have held:=texActualSelectedFirstCounterWriteTapeCustodyMaterial h0 hc hb hp hB hd hr hg D ready.tapeB after.tapeB ALo afterB
  refine ⟨?_,?_,?_⟩
  · intro z lo hi
    have left:= (held z).2.2.2.2.2
    by_cases edge:z=Bc-2
    · rw [edge] at left ⊢
      have notW:Bc-2≠W:=by
        have q:W≤W+Int.ofNat (8*m+k):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
        have r:ALo≤Bc-2:=by dsimp only [ALo]; have h:0≤Int.ofNat (scale-1):=Int.ofNat_le.mpr (Nat.zero_le _); omega
        exact ne_of_gt ((q.trans_lt gap).trans_le r)
      exact left.trans (mirrorLeft.trans (decide_eq_false notW).symm)
    · rw [toB] at left
      exact left.trans (inv.wLeft z lo (lt_of_le_of_ne hi edge))
  · intro z lo hi
    have f:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (ready.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (pack.cue.tapeB z)):=by
      rw [toB]
      exact finalRaw z
    have raw:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr (ready.tapeB z) (pack.cue.tapeB z) f
    have hiRight:z≤Bc-1:=hi.trans (by omega : Bc-2≤Bc-1)
    have notRight:z≠Bc-1:=by omega
    have cueExact : decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB z)=(1:Fin 2))=
      decide (z=Bp∨z=Bc-1):=cueHome z lo hiRight
    have inside : (z=Bp∨z=Bc-1)↔z=Bp:=⟨fun h=>h.elim id (fun h=>False.elim (notRight h)),Or.inl⟩
    exact (held z).1.trans ((congrArg (fun t=>decide (t=(1:Fin 2))) raw.2.2.2).trans
      (cueExact.trans (decide_eq_decide.mpr inside)))
  · intro l z lo hi
    have h:texEpochLaneGuideRead D hg (ready.tapeB z) l.castSucc=false:=by rw [toB]; exact moving.2.2.1 l z lo hi
    exact ((held z).2.2.2.2.1 l.castSucc).trans h

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveBFieldsAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    TexActualFirstMovingLiveBFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler target A1 Bp Dp W Bc B0 ALo K L m scale e logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after :=by
  intro L e m scale Dp W H Bc B0 ALo A2 gr lanePaid ready pPaid rPaid readyPaid d decisionPaid after qAt sign used
    factor markedFactor dChart low right referenceLow cueLow
  have station:=texActualFirstDecisionLiveStationAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  have corridor:=texActualFirstDecisionLiveCorridorAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  exact ⟨station.1,station.2.1,station.2.2.1,station.2.2.2.1,station.2.2.2.2,corridor.1,corridor.2.1,corridor.2.2⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveHistoryAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    TexActualMovingLiveHistoryFullReferenceMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler
      target A1 Bp Dp W Bc B0 ALo K L m scale e 0 logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after.tapeB after :=by
  intro L e m scale Dp W H Bc B0 ALo A2 gr lanePaid ready pPaid rPaid readyPaid d decisionPaid after qAt sign used
    factor markedFactor dChart low right referenceLow cueLow
  have aa : TexActualFirstMovingLiveAFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler target A1 Bp Dp W Bc B0 ALo K L m scale e logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after :=
    texActualFirstDecisionLiveAFieldsAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  have bb : TexActualFirstMovingLiveBFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler target A1 Bp Dp W Bc B0 ALo K L m scale e logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after :=
    texActualFirstDecisionLiveBFieldsAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding referenceA target cost actual factor markedFactor dChart low right referenceLow cueLow
  have up:0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have slotRoom:2≤2^scale:=by
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤scale from up)
    simpa only [Nat.pow_one] using h
  exact texActualFirstMovingLiveHistoryOfFieldsMaterial ha0 hp hN hw ha hA h0 hc hb hB hd hh hr hg D E filler target A1 Bp Dp W Bc B0 ALo K L m scale e logical pack.logicalOut pack.logicalOut.head sign used
      (fun l=>texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)) referenceA after (by omega) aa bb

end TwoTapes.Physical.Preparation
