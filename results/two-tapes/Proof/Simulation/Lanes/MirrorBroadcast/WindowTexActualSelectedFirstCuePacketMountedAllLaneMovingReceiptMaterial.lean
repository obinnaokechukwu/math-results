module
public import WindowTexActualSelectedFirstCuePacketAllLaneInvariantMaterial
public import WindowTexActualSelectedAllLanePhysicalTableMaterial
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexActualInitialLaneNormalizeMovingStepChartsMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- Actual mounted end packet with additional proven moving inlet
chart from the same local all-lane physical measured run. Same
cue reference A words, real later ordinary short rulers and cleared
physical lane flags. A proposition name, not assumed execution. -/
def TexActualSelectedFirstCuePacketMountedAllLaneMovingReceiptMaterial {q a b p h k g u v : Nat}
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
    (epochStart price row s K blocks : Nat) (A1 Bp : Int)
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
      (OriginalPaperParallelAction k (Fin g)))
    (logical : TexActualVirtualRecordMaterial k g) (ordinal cursor : Nat)
    (read : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Fin g)
    (marked : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Fin k→Bool)
    (recordLeft : Fin (TexEpochRecordGuideSize h*TexFixedArithFullB p b)→Bool)
    (returned cueMode readyMode : Fin q)
    (ownsA ownsB writesA writesB : Int→Prop)
    (pack : TexActualSelectedFirstCueParentPacketMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E lane filler
      S P source coins epochStart price row s K blocks A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode ownsA ownsB writesA writesB) : Prop :=
    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let Dp:=Bp+Int.ofNat s
    let _W:=Dp+Int.ofNat (4*L+1)
    let Bc:=Dp+Int.ofNat (4*L+1+(blocks+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((blocks+1)*m-1))
    let qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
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
      let globalR:=run S pack.cue
      let ready:=globalR paid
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
      ready.state=readyMode ∧ ready.tapeA=(R paid).tapeA ∧ ready.tapeB=(R paid).tapeB ∧
      ready.headA=A1+Int.ofNat (K*m) ∧ ready.headB=Dp+Int.ofNat (4*L+1+m) ∧
      texUnitOriginalRunWork (originalPaperPreDriver P) source coins (pack.paid+paid) start=
        some (texActualNonrootPhysicalWrap (u:=u) ready pack.virt pack.ord pack.co pack.cur pack.lat,
          pack.allReports++texTwoTapeOriginalQuietReports globalR pack.cur pack.ord 0 paid) ∧
      (∀ t≤pack.paid+paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
        ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1))

end TwoTapes.Physical.Preparation
