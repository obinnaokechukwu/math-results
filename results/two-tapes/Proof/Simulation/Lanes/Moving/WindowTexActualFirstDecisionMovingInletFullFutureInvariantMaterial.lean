module
public import WindowTexActualSelectedFirstCuePacketRawRightFullWindowChartMaterial
public import WindowTexActualInitialFutureIncomingStationaryCoordinateMaterial
public import WindowTexActualMovingFutureIncomingAfterMeasuredSuccessMaterial
public import WindowTexActualFirstMovingHeaderFromMountedCueMaterial
public import WindowTexActualFirstMovingChartsFromCompletedLaneInvariantMaterial
public import WindowTexActualSelectedFirstCuePacketMountedReservedAtChosenCostMaterial
public import WindowTexActualSelectedFirstCuePacketMirrorDigitsMaterial
public import WindowTexActualSelectedFirstCuePacketWholeStationarySemanticMaterial
public import WindowTexActualSelectedFirstCuePacketMountedReadyInletMaterial
public import WindowTexActualFirstCounterWriteKeepsWholeWindowMaterial
public import WindowTexActualEnlargedMovingSaverIncomingGrantsMaterial
public import WindowTexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial
public import WindowTexActualSelectedEnlargedCue79FromInputReceiptMaterial
public import WindowTexActualLateMovingFullHeaderWriterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- All actual first-moving inlet charts on the already attained same-cost physical decision endpoint, from the real measured first strict child, whole initial-lane invariant and actual one-digit ready correction. No further physical execution assumed. -/
theorem texActualFirstDecisionMovingInletFullFutureInvariantMaterial {q a b p h k g u v:Nat}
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
    (cost:Fin k→Nat)
    (receipt : TexActualSelectedFirstCuePacketMountedAllLaneMovingCostReceiptMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K (k+10) A1 Bp start logical ordinal cursor read marked recordLeft
      returned cueMode readyMode ownsA ownsB writesA writesB pack cost)
    (after:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b)) :

    let L:=2^s
    let e:=texShortExponent s
    let m:=2^e
    let scale:=texShortScale s
    let N:=2^scale-2
    let Dp:=Bp+Int.ofNat s
    let W:=Dp+Int.ofNat (4*L+1)
    let H:=W+Int.ofNat (6*m)
    let Bc:=Dp+Int.ofNat (4*L+1+(k+10+2)*m)
    let B0:=Dp+Int.ofNat (4*L+1+((k+10+1)*m-1))
    let ALo:=Bc-2-Int.ofNat (scale-1)
    let A2:=A1+Int.ofNat (K*m)
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let Hdr:=texActualLateMovingFullHeaderWriterMaterial hd hr gr
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let paid:=texActualLaneClockMaterial cost (k-1+1)+((4*L+1)+(m+m)+(K*m+1))
    let ready:=run S pack.cue paid
    let qAt:=fun l : Fin k=>(Int.ofNat (2*L)+pack.logicalOut.head l-logical.head l).toNat
    let sign:=fun l=>texActualInitialLaneReverseMaterial L (qAt l)
    let used:=fun l=>texActualInitialLaneUsedMaterial L (qAt l)
    (∀ w j,(read w j,marked w j)=texActualSelectedRecordColumnMaterial hp hd hr hg E w j) →
    (∀ w l,marked w l=texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E l w) →
    (∀ i≤4*L,texEpochRecordLeftRead hg (pack.cue.tapeB (Dp+Int.ofNat i))=decide (i=0) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (pack.cue.tapeB (Dp+Int.ofNat i))=(if i=4*L then (1:Fin 2) else 0)) →
    (∀ j<2^scale,∀ t<K*m,rulerLowBit (unitRulerBits (nav (pack.cue.tapeA (A1+Int.ofNat (j*(K*m)+t)))))=decide (t=0)) →
    texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (pack.cue.tapeB (Bc-1))=1 →
    after.tapeB=overwrite ready.tapeB ALo (F.put (ready.tapeB ALo) true) →
    (∀ z,nav (after.tapeA z)=nav (ready.tapeA z)) →
    (∀ z j,texEpochIncomingSlotDatum hp E (after.tapeA z) j=texEpochIncomingSlotDatum hp E (ready.tapeA z) j) →
    (∀ l,used l≤m) ∧
    (0<N → ∀ l:Fin k,∀ i<m,(texEpochIncomingSlotDatum hp E (after.tapeA (A2+Int.ofNat i)) l).2=decide (i<used l)) ∧
    (∀ l i,i≤6*m → texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld gr (after.tapeB (W+Int.ofNat i))) l=
      (pack.logicalOut.data l (texActualOrientedWindowColumnMaterial (pack.logicalOut.head l) m (sign l) i),
       decide (texActualOrientedWindowColumnMaterial (pack.logicalOut.head l) m (sign l) i=pack.logicalOut.head l))) ∧
    (∀ l,texEpochLaneGuideRead D hg (after.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) ∧
    (∀ i≤4*m,rulerLowBit (unitRulerBits (nav (after.tapeA (A2+Int.ofNat i))))=decide (i=0)) ∧
    (∀ i≤6*m,texEpochRecordLeftRead hg (after.tapeB (W+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤6*m,texEpochLaneGuideRead D hg (after.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,H≤z → z≤W+Int.ofNat (8*m) → texEpochLaneGuideRead D hg (after.tapeB z) (Fin.last k)=decide (z=H)) ∧
    (∀ l:Fin k,∀ z,H<z → z≤Bc-2 → texEpochLaneGuideRead D hg (after.tapeB z) l.castSucc=false) ∧
    (∀ z,H≤z → z≤Bc-1 → guide (after.tapeB z)=decide (z=Bc-1)) ∧
    ((∀ i<e,let w:=after.tapeB (Bc+Int.ofNat i);Hdr.token w=true∧Hdr.first w=decide (i=0)∧Hdr.last w=decide (i+1=e)) ∧
      (e=0 → Hdr.token (after.tapeB Bc)=false)) ∧
    (∀ i<m,let w:=unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr (after.tapeB (B0+Int.ofNat i))));
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
    (∀ i≤m+1,texEpochRecordLeftRead hg (after.tapeB (H+Int.ofNat i))=false) ∧
    (∀ z,W≤z → z≤Bc-1 → guide (after.tapeB z)=decide (z=Bc-1)) ∧
    (∀ l j,j<N→∀ i,i<used l→
      (texEpochIncomingSlotDatum hp E (after.tapeA (A2+Int.ofNat (j*(K*m)+i))) l).1=
        pack.logicalOut.data l (texActualSignedWindowColumnMaterial pack.logicalOut.head (fun _=>sign l) m (6*m+1+j*used l+i) l)) ∧
    TexActualMovingFutureIncomingMaterial hp E A1 K m (2^scale) 1 pack.logicalOut.head sign used filler pack.logicalOut after.tapeA :=by
  intro L e m scale N Dp W H Bc B0 ALo A2 gr F Hdr guide nav paid ready qAt sign used
    factor markedFactor dChart initialLow rightTag afterB afterNav afterDatum
  have mirrorGuides:=texActualSelectedFirstCuePacketMirrorDigitsMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode ownsA ownsB writesA writesB pack binding
  have reserved:=texActualSelectedFirstCuePacketMountedReservedAtChosenCostMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack markedFactor binding dChart mirrorGuides cost receipt
  have hdrReady:=texActualFirstMovingHeaderFromMountedCueMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K positive Kroom A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode readyMode ownsA ownsB writesA writesB pack binding cost receipt
  have station:=texActualSelectedFirstCuePacketWholeStationarySemanticMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode ownsA ownsB writesA writesB pack factor binding
  obtain ⟨_,_,_,inv,moving,finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  let localOut:=phaseSpliceView (texActualR6LaneEntryMaterial k) prefixOut
  have fit:= (texLiteralAllocatorWidthTimesSlots s).1
  have up:0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have slotRoom:2≤2^scale:=by
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤scale from up)
    simpa only [Nat.pow_one] using h
  have fit2:2*m≤L:=by
    have mfit:=Nat.mul_le_mul_right m slotRoom
    change 2^scale*m=L at fit
    omega
  obtain ⟨reports,virtual,_,_,_⟩:=pack.virtualExit
  have coords (l:Fin k):=texActualFirstReturnedLaneCoordinatesMaterial source cursor L m (by omega : m≤L) logical pack.logicalOut reports virtual l
  have headBound:= (texActualVirtualRunLengthAndHeadEnvelope source m cursor logical pack.logicalOut reports virtual).2
  have charts:=texActualFirstMovingChartsFromCompletedLaneInvariantMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E filler A1 Dp Bc B0 K N m L qAt
    logical pack.logicalOut fit2 (fun l=>(coords l).1) headBound (fun l=>(coords l).2.2.2.2.1) pack.cue.tapeA pack.cue.tapeB localOut ready
    (readyA.trans aEcho) (readyB.trans bEcho) inv moving station
  have rightChart:=texActualSelectedFirstCuePacketRawRightChartMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler S P
    source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
    ownsA ownsB writesA writesB pack binding rightTag
  have readyPhysical:=texActualSelectedFirstMovingReadyPhysicalChartsMaterial hp hN hw ha hA h0 hc hb hB hd hh hr D hg
    A1 W Bc B0 m K (2^scale) (Nat.two_pow_pos e) Kroom slotRoom pack.cue.tapeA prefixOut.tapeA ready.tapeA
    pack.cue.tapeB prefixOut.tapeB ready.tapeB (readyA.trans aEcho) (readyB.trans bEcho) moving.1 initialLow
    inv.bShort inv.wHigh moving.2.2.1 finalRaw rightChart
  have held:=texActualSelectedFirstCounterWriteTapeCustodyMaterial h0 hc hb hp hB hd hr hg D
    ready.tapeB after.tapeB ALo afterB
  have whole:=texActualFirstCounterWriteKeepsWholeWindowMaterial h0 hc hb hp hB hd hr hg s k positive Bp ready.tapeB after.tapeB afterB
  have gap:=texActualEnlargedFirstCounterBeyondAllWindowSignCellsMaterial s k positive Bp
  have lowBefore:ALo≤Bc-2:=by dsimp only [ALo]; have h:0≤Int.ofNat (scale-1):=Int.ofNat_le.mpr (Nat.zero_le _); omega
  have WRoom:W+Int.ofNat (6*m)<Bc-2:=by
    have hw:W+Int.ofNat (6*m)≤W+Int.ofNat (8*m+k):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    exact ((hw.trans_lt gap).trans_le lowBefore)
  refine ⟨charts.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ordinary l i hi
    rw [afterDatum]
    exact charts.2.1 ordinary l i hi
  · intro l i hi
    have bound:W+Int.ofNat i≤W+Int.ofNat (8*m+k):=Int.add_le_add_left (Int.ofNat_le.mpr (by omega)) _
    rw [whole _ bound]
    exact charts.2.2.1 l i hi
  · intro l
    exact ((held _).2.2.2.2.1 (Fin.last k)).trans (charts.2.2.2.1 l)
  · intro i hi
    rw [afterNav]
    exact readyPhysical.2.1 i hi
  · intro i hi
    have a:W≤W+Int.ofNat i:=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have b:W+Int.ofNat i<Bc-2:=(Int.add_le_add_left (Int.ofNat_le.mpr hi) _).trans_lt WRoom
    have l:texEpochRecordLeftRead hg (ready.tapeB (W+Int.ofNat i))=decide (W+Int.ofNat i=W):=charts.2.2.2.2.1 _ a b
    have index:W+Int.ofNat i=W ↔ i=0:=by
      change W+(i:Int)=W ↔ i=0
      omega
    exact (held _).2.2.2.2.2.trans (l.trans (decide_eq_decide.mpr index))
  · intro i hi
    exact ((held _).2.2.2.2.1 (Fin.last k)).trans (charts.2.2.2.2.2.1 i hi)
  · intro z lo hi
    exact ((held z).2.2.2.2.1 (Fin.last k)).trans (reserved z lo hi)
  · intro l z lo hi
    exact ((held z).2.2.2.2.1 l.castSucc).trans (charts.2.2.2.2.2.2 l z lo.le hi)
  · intro z lo hi
    exact (held z).1.trans (readyPhysical.2.2.2.1 z lo hi)
  · have keep (z:Int)(hz:Bc≤z):after.tapeB z=ready.tapeB z:=by
      have neq:z≠ALo:=ne_of_gt ((by omega : ALo<Bc).trans_le hz)
      rw [afterB]
      unfold overwrite
      rw [ite_eq_right neq]
    refine ⟨?_,?_⟩
    · intro i hi
      have h:=keep (Bc+Int.ofNat i) (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _)))
      have fields:=hdrReady.1 i hi
      exact ⟨(congrArg Hdr.token h).trans fields.1,(congrArg Hdr.first h).trans fields.2.1,(congrArg Hdr.last h).trans fields.2.2⟩
    · intro hz
      exact (congrArg Hdr.token (keep Bc le_rfl)).trans (hdrReady.2 hz)
  · intro i hi
    have h:=held (B0+Int.ofNat i)
    exact ⟨h.2.1.trans (readyPhysical.1 i hi).1,h.2.2.1.trans (readyPhysical.1 i hi).2⟩
  · intro i hi
    have mp:0<m:=Nat.two_pow_pos _
    have lower:W<H+Int.ofNat i:=by
      dsimp only [H]
      have a:0<Int.ofNat (6*m):=Int.ofNat_lt.mpr (Nat.mul_pos (by decide) mp)
      have nonneg:0≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    have upper:H+Int.ofNat i<Bc-2:=by
      have b:6*m+i≤8*m+k:=by omega
      have t:H+Int.ofNat i≤W+Int.ofNat (8*m+k):=by
        dsimp only [H]
        have c:Int.ofNat (6*m+i)≤Int.ofNat (8*m+k):=Int.ofNat_le.mpr b
        rw [show Int.ofNat (6*m+i)=Int.ofNat (6*m)+Int.ofNat i from (Int.ofNat_add_ofNat _ _).symm] at c
        omega
      exact (t.trans_lt gap).trans_le lowBefore
    have h:texEpochRecordLeftRead hg (ready.tapeB (H+Int.ofNat i))=decide (H+Int.ofNat i=W):=
      charts.2.2.2.2.1 _ lower.le upper
    exact (held _).2.2.2.2.2.trans (h.trans (decide_eq_false (ne_of_gt lower)))
  · intro z lo hi
    have cueFull:=texActualSelectedFirstCuePacketRawRightFullWindowChartMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
      S P source coins epochStart price row s K (k+10) positive Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft returned cueMode
      ownsA ownsB writesA writesB pack binding rightTag
    have tapeEq:ready.tapeB=prefixOut.tapeB:=readyB.trans bEcho
    have f:texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (ready.tapeB z))=
        texEpochMirrorRawControl hp hd hh hr (stationarySlotOld gr (pack.cue.tapeB z)):=by
      rw [tapeEq]
      exact finalRaw z
    have factor:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr (ready.tapeB z) (pack.cue.tapeB z) f
    exact (held z).1.trans ((congrArg (fun t=>decide (t=(1:Fin 2))) factor.2.2.2).trans (cueFull z lo hi))
  · intro l j hj i hi
    have scaleEq:L=(N+2)*m:=by
      have nEq:N+2=2^scale:=by dsimp only [N]; omega
      rw [nEq]
      exact fit.symm
    have active:i<m:=hi.trans_le (charts.1 l)
    obtain ⟨t,ht,address,coord⟩:=texActualInitialFutureIncomingStationaryCoordinateMaterial logical pack.logicalOut l Dp L m N (qAt l) j i
      scaleEq hj (coords l).1 (headBound l) (charts.1 l) hi
    have cell:=inv.doneIncoming l l.isLt j hj i active
    change texEpochIncomingSlotDatum hp E (localOut.tapeA (A2+Int.ofNat (j*(K*m)+i))) l=
      if i<used l then
        ((texActualSelectedRecordColumnMaterial hp hd hr hg E (pack.cue.tapeB
          (texWindowTemplateBAddress (sign l) (texActualInitialLaneIncomingStartMaterial Dp N m L (qAt l)) (j*used l+i))) l).1,true)
      else (filler,false) at cell
    rw [ite_eq_left hi,address,station t ht l,coord] at cell
    rw [afterDatum,readyA.trans aEcho]
    exact congrArg Prod.fst cell
  · unfold TexActualMovingFutureIncomingMaterial
    intro d dBound l i hi
    have dLive:d<N:=by dsimp only [N]; omega
    have scaleEq:L=(N+2)*m:=by
      have nEq:N+2=2^scale:=by dsimp only [N]; omega
      rw [nEq]
      exact fit.symm
    have offset:A1+Int.ofNat ((1+d)*(K*m))+Int.ofNat i=A2+Int.ofNat (d*(K*m)+i):=by
      dsimp only [A2]
      rw [Nat.add_mul,Nat.one_mul]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add]
      omega
    rw [offset,afterDatum,readyA.trans aEcho]
    have cell:=inv.doneIncoming l l.isLt d dLive i hi
    change texEpochIncomingSlotDatum hp E (localOut.tapeA (A2+Int.ofNat (d*(K*m)+i))) l=
      if i<used l then
        ((texActualSelectedRecordColumnMaterial hp hd hr hg E (pack.cue.tapeB
          (texWindowTemplateBAddress (sign l) (texActualInitialLaneIncomingStartMaterial Dp N m L (qAt l)) (d*used l+i))) l).1,true)
      else (filler,false) at cell
    by_cases active:i<used l
    · obtain ⟨t,ht,address,coord⟩:=texActualInitialFutureIncomingStationaryCoordinateMaterial logical pack.logicalOut l Dp L m N (qAt l) d i
        scaleEq dLive (coords l).1 (headBound l) (charts.1 l) active
      rw [ite_eq_left active,address,station t ht l,coord] at cell
      rw [ite_eq_left active]
      exact cell
    · rw [ite_eq_right active] at cell ⊢
      exact cell

end TwoTapes.Physical.Preparation
