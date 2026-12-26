module
public import WindowTexActualSelectedFirstCuePacketAllLaneInvariantMaterial
public import WindowTexActualSelectedEnlargedAllLaneGrantsMaterial
public import WindowTexActualSelectedInitialAllLaneMovingRawControlMeasuredMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
public import WindowTexActualSelectedInitialAllLaneMovingRawControlReservedGuideMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Same compact measured cue packet with genuine complete mirror
guide digits at Bc−2, not merely marker conjunction. Initialize the
actual moving companion on the same cue reference A words; the
same physical complete all-lane measured bank keeps these charts
through every genuine lane and final10. -/
theorem texActualSelectedFirstCuePacketAllLaneMovingReservedMeasuredMaterial {q a b p h k g u v : Nat}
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
    let W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    TexActualSelectedFirstCueLocalBindingMaterial hk D hg hp h0 hc hb hB hN hw ha hA hd hh hr E
      pack.reset pack.cue s blocks Bp →
    (∀ i≤4*L,texEpochRecordLeftRead hg (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr (texEpochRecordGuidePos hg) (pack.cue.tapeB (Dp+Int.ofNat i))=
        (if i=4*L then (1:Fin 2) else 0)) →
    (∀ j : Fin (k+1),texEpochLaneGuideRead D hg (pack.cue.tapeB (Bc-2)) j=decide (j=Fin.last k)) →
    let scale:=texShortScale s
    let N:=2^scale-2
    let localSeed:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
    let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
    let comps:=fun (lane : Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E lane filler neg
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let launch:=texActualR6LaneEntryMaterial k
    let cap:=(7*K+2*(k+10)+2*k+114)*L
    ∃ cost : Fin k→Nat,
      let lanePrefix:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
      let prefixSeed:=texActualFixedLanePrefixSeedMaterial localSeed (k-1)
      let prefixPaid:=texActualLaneClockMaterial cost (k-1+1)
      let prefixOut:=run lanePrefix prefixSeed prefixPaid
      let Nmode:=texActualR6OneLaneCountMaterial k*(k-1+1)
      let dHigh:=fun (w : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b))=>texEpochLaneGuideRead D hg w (Fin.last k)
      let lo:=fun w=>rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)
      let hi:=fun w=>rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)
      let nav:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
      let _last:=texActualFirstMovingLaunch10TableMaterial dHigh lo hi nav
      let lastPaid:=(4*L+1)+(m+m)+(K*m+1)
      let T:=texActualSelectedAllLanePhysicalTableMaterial hk ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler
      let seed:=phaseSpliceOldCfg 10 prefixSeed
      let paid:=prefixPaid+lastPaid
      let R:=run T seed
      let stop : Fin (Nmode+10):=⟨Nmode+10-1,by omega⟩
      (∀ j : Fin k,0<cost j∧cost j≤cap) ∧
      TexEpochMeasuredBankCut T seed paid stop ownsA ownsB ∧
      paid≤(k*(7*K+2*(k+10)+2*k+114)+K+6)*L ∧
      TexActualInitialLaneInvariantMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler A1 Dp Bc B0 K N m L qAt pack.cue.tapeB
        k (phaseSpliceView launch prefixOut) ∧
      TexActualInitialLaneMovingChartsMaterial hN hw ha hA hp D hg A1 Dp Bc K N m L k pack.cue.tapeA pack.cue.tapeB
        (phaseSpliceView launch prefixOut) ∧
      (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (prefixOut.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (pack.cue.tapeB z))) ∧
      (R paid).tapeA=prefixOut.tapeA ∧ (R paid).tapeB=prefixOut.tapeB ∧
      (R paid).headA=A1+Int.ofNat (K*m) ∧ (R paid).headB=Dp+Int.ofNat (4*L+1+m) ∧
      (∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m) →
        texEpochLaneGuideRead D hg ((R paid).tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) :=by
  subst blocks
  intro L e m Dp W Bc B0 qAt markedFactor binding dChart mirrorGuides scale N localSeed
  have initial:=texActualSelectedFirstCuePacketAllLaneInvariantMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P
    source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
    ownsA ownsB writesA writesB pack markedFactor binding dChart
  obtain ⟨inv,qFit,stationEnd⟩:=initial
  have raw:=pack.inputCue
  have rawRectA:=raw.2.2.2.2.2.2.2.2.2.2.2.1
  have bRect:=raw.2.2.2.2.2.2.2.2.2.2.2.2
  have aRect : ∀ z,A1≤z → z<A1+Int.ofNat (K*L) → ownsA z∧writesA z:=by
    have h : (phaseSpliceView (0:Fin 3) pack.reset).headA=A1:=pack.resetA
    rw [h] at rawRectA
    exact rawRectA
  obtain ⟨mp,up,uScale,header,product,room,shortHigh,parentA,station,corridor,deposit,parentB⟩:=
    texActualSelectedEnlargedAllLaneGrantsMaterial s k K positive Kroom A1 Bp ownsA ownsB writesA writesB aRect bRect
  have clean (l : Fin k) (z : Int) (lo : Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)≤z) (hi : z≤Bc-2) :
      texEpochLaneGuideRead D hg (localSeed.tapeB z) l.castSucc=false:=by
    have notLast : l.castSucc≠Fin.last k:=by
      intro eq
      have h:=congrArg Fin.val eq
      change l.val=k at h
      exact (Nat.ne_of_lt l.isLt) h
    change texEpochLaneGuideRead D hg (pack.cue.tapeB z) l.castSucc=false
    by_cases atMirror : z=Bc-2
    · rw [atMirror,mirrorGuides,decide_eq_false notLast]
    · have bound : z<pack.reset.headB-2:=by
        have bEq : pack.reset.headB=Bc:=pack.resetB
        rw [bEq]
        omega
      have below : Bp+Int.ofNat s+Int.ofNat (4*2^s+1)≤z:=by
        change Dp+Int.ofNat (4*L+1)≤z
        have nonneg : (0:Int)≤Int.ofNat (6*m):=Int.ofNat_le.mpr (Nat.zero_le _)
        omega
      have h:=(pack.cueGuide z below bound).2.1 l.castSucc
      exact h.trans (decide_eq_false (fun eq=>notLast eq.1))
  have moving:=texActualInitialLaneMovingChartsInitialMaterial hN hw ha hA hp D hg A1 Dp Bc K N m L localSeed clean
  have gap:W+Int.ofNat (8*m)<Bc-2:=by
    have wide:8*m+2<(k+10+2)*m:=by
      have roomM:12*m≤(k+10+2)*m:=Nat.mul_le_mul_right m (by omega)
      have mpos : 1≤m:=Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0<2))
      omega
    have wideZ:Int.ofNat (8*m+2)<Int.ofNat ((k+10+2)*m):=Int.ofNat_lt.mpr wide
    dsimp only [W,Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at wideZ ⊢
    omega
  have reserved (z:Int)(lo:W+Int.ofNat (6*m)≤z)(hi:z≤W+Int.ofNat (8*m)):
      texEpochLaneGuideRead D hg (localSeed.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)):=by
    have wlo:W≤W+Int.ofNat (6*m):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have cap:z<pack.reset.headB-2:=by rw [pack.resetB]; exact hi.trans_lt gap
    have actual:=(pack.cueGuide z (wlo.trans lo) cap).2.1 (Fin.last k)
    change texEpochLaneGuideRead D hg (pack.cue.tapeB z) (Fin.last k)=_
    exact actual.trans (decide_eq_decide.mpr ⟨fun h=>h.2,fun h=>⟨rfl,h⟩⟩)
  exact texActualSelectedInitialAllLaneMovingRawControlReservedGuideMeasuredMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler
    A1 Bp Dp Bc B0 K N m L s scale qAt hk mp up uScale header Kroom product rfl rfl room shortHigh
    (fun l=>(qFit l).1) (fun l=>(qFit l).2) pack.cue.tapeB stationEnd ownsA ownsB writesA writesB parentA station corridor deposit bRect parentB localSeed inv pack.cue.tapeA moving (fun _=>rfl) reserved

end TwoTapes.Physical.Preparation
