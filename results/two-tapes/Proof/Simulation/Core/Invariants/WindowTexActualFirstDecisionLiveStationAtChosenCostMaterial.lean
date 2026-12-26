module
public import WindowTexActualFirstDecisionMountedAtCostMaterial
public import WindowTexActualSelectedFirstCuePacketWholeStationarySemanticMaterial
public import WindowTexActualMovingWritebackActualTrailGeometryMaterial
public import WindowTexActualFirstCounterWriteKeepsWholeWindowMaterial
public import WindowTexActualMovingStationaryOutsideCoveredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveStationAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    TexActualMovingStationaryOutsideCoveredMaterial
      (fun w l=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld gr w) l)
      Dp L m 0 logical pack.logicalOut.head sign used pack.logicalOut after.tapeB ∧
    (∀z,Dp≤z→z≤Dp+Int.ofNat (4*L)→texEpochRecordLeftRead hg (after.tapeB z)=decide (z=Dp)) ∧
    (∀z,Dp≤z→z≤Dp+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (after.tapeB z) (Fin.last k)=decide (z=Dp+Int.ofNat (4*L))) ∧
    (∀l:Fin k,∀z,Dp≤z→z≤Dp+Int.ofNat (4*L)→texEpochLaneGuideRead D hg (after.tapeB z) l.castSucc=
      decide (z=texActualInitialLaneTrailingAtMaterial Dp m L (qAt l))) ∧
    (∀l,logical.head l+(texActualInitialLaneTrailingAtMaterial Dp m L (qAt l)-Dp)-Int.ofNat (2*L)=
      texActualSignedWindowColumnMaterial pack.logicalOut.head sign m 0 l) :=by
  intro L _e m scale Dp W _H _Bc _B0 ALo _A2 _gr _lanePaid ready _pPaid _rPaid _readyPaid _d _decisionPaid after qAt _sign used
    factor _markedFactor _dChart _low _right _referenceLow _cueLow
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have afterB:=actual.2.2.2.2.1
  have _afterNav:=actual.2.2.2.2.2.2.2.1
  have _afterExterior:=actual.2.2.2.2.2.2.2.2.2.1
  have station:=texActualSelectedFirstCuePacketWholeStationarySemanticMaterial hp ha0 hN hw ha hA h0 hc hb hB hd hh hr hg D E hk lane filler
    S P source coins epochStart price row s K (k+10) positive _Kroom rfl A1 Bp start logical ordinal cursor read marked recordLeft
    returned cueMode ownsA ownsB writesA writesB pack factor _binding
  obtain ⟨_,_,_,inv,_moving,_finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  let localOut:=phaseSpliceView (texActualR6LaneEntryMaterial k) prefixOut
  have _toA:ready.tapeA=localOut.tapeA:=readyA.trans aEcho
  have toB:ready.tapeB=localOut.tapeB:=readyB.trans bEcho
  have up:0<scale:=by change 0<min s (2+s.log2/5); exact Nat.lt_min.mpr ⟨positive,by omega⟩
  have slotRoom:2≤2^scale:=by
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤scale from up)
    simpa only [Nat.pow_one] using h
  have mp:0<m:=Nat.two_pow_pos _
  have width:2^scale*m=L:=(texLiteralAllocatorWidthTimesSlots s).1
  have fit:2*m≤L:=by
    rw [←width]
    exact Nat.mul_le_mul_right _ slotRoom
  have fitM:m≤L:=by omega
  have gap:=texActualEnlargedFirstCounterBeyondAllWindowSignCellsMaterial s k positive Bp
  have stationBefore:∀ i≤4*L,Dp+Int.ofNat i<ALo:=by
    intro i hi
    have a:Dp+Int.ofNat i<W:=by
      dsimp only [W]
      exact Int.add_lt_add_left (Int.ofNat_lt.mpr (by omega)) _
    have b:W≤W+Int.ofNat (8*m+k):=Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    exact a.trans_le (b.trans gap.le)
  have stationEcho (i:Nat)(hi:i≤4*L):after.tapeB (Dp+Int.ofNat i)=ready.tapeB (Dp+Int.ofNat i):=by
    rw [afterB]
    unfold overwrite
    rw [ite_eq_right (ne_of_lt (stationBefore i hi))]
  have addr (z:Int)(lo:Dp≤z)(hi:z≤Dp+Int.ofNat (4*L)):∃i≤4*L,z=Dp+Int.ofNat i:=by
    let i:=(z-Dp).toNat
    have cast:Int.ofNat i=z-Dp:=Int.toNat_of_nonneg (by omega)
    exact ⟨i,Int.ofNat_le.mp (by change Int.ofNat i≤Int.ofNat (4*L); rw [cast]; omega),by rw [cast]; omega⟩
  obtain ⟨reports,virtual,_,_,_⟩:=pack.virtualExit
  have coords (l:Fin k):=texActualFirstReturnedLaneCoordinatesMaterial source cursor L m fitM logical pack.logicalOut reports virtual l
  have headBound:=(texActualVirtualRunLengthAndHeadEnvelope source m cursor logical pack.logicalOut reports virtual).2
  have trail:=texActualMovingWritebackActualTrailGeometryMaterial logical pack.logicalOut Dp L m (2^scale) 0 mp fit width.symm
    (by omega) qAt used (fun l=>(coords l).1) headBound (fun l=>(coords l).2.2.2.2.1)
  refine ⟨?_,?_,?_,?_,trail.1⟩
  · intro i hi l _coordinate _outside
    rw [stationEcho i hi,toB]
    change texActualSelectedRecordColumnMaterial hp hd hr hg E (localOut.tapeB (Dp+Int.ofNat i)) l=_
    unfold texActualSelectedRecordColumnMaterial
    rw [inv.stationRaw i hi]
    exact station i hi l
  · intro z lo hi
    obtain ⟨i,cap,rfl⟩:=addr z lo hi
    rw [stationEcho i cap,toB]
    exact (inv.stationLeft i cap).trans (decide_eq_decide.mpr (show i=0 ↔ Dp+Int.ofNat i=Dp from ⟨fun h=>by rw [h]; simp,fun h=>Int.ofNat_inj.mp (Int.add_left_cancel (h.trans (Int.add_zero Dp).symm))⟩))
  · intro z lo hi
    obtain ⟨i,cap,rfl⟩:=addr z lo hi
    rw [stationEcho i cap,toB]
    exact (inv.stationHigh hk i cap).trans (decide_eq_decide.mpr (show i=4*L ↔ Dp+Int.ofNat i=Dp+Int.ofNat (4*L) from ⟨fun h=>by rw [h],fun h=>Int.ofNat_inj.mp (Int.add_left_cancel h)⟩))
  · intro l z lo hi
    obtain ⟨i,cap,rfl⟩:=addr z lo hi
    rw [stationEcho i cap,toB]
    exact inv.doneCue l l.isLt i cap

end TwoTapes.Physical.Preparation
