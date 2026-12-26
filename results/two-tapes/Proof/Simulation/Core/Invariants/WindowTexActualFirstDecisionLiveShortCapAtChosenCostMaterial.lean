module
public import WindowTexActualFirstDecisionMountedAtCostMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

theorem texActualFirstDecisionLiveShortCapAtChosenCostMaterial {q a b p h k g u v:Nat}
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
    (∀i<m,let w:=texActualDetectorFixedShortRead hp ha hA (after.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
    (∀i≤6*m,texEpochSlotOneWindowCap (after.tapeA (A1+Int.ofNat i))=decide (i=6*m)) ∧
    (∀i,i+1<2^scale→1<i→∀t<m,
      let w:=texActualDetectorFixedShortRead hp ha hA (after.tapeA (A1+Int.ofNat (i*(K*m)+t)))
      rulerLowBit w=decide (t=0)∧rulerHighBit w=decide (t+1=m)) :=by
  intro _L _e m scale _Dp _W _H _Bc _B0 _ALo A2 _gr _lanePaid ready _pPaid _rPaid _readyPaid _d _decisionPaid after _qAt _sign _used
    _factor _markedFactor _dChart _low _right _referenceLow _cueLow
  unfold TexActualFirstDecisionMountedAtCostMaterial at actual
  have receipt:=actual.1
  have _afterB:=actual.2.2.2.2.1
  have _afterNav:=actual.2.2.2.2.2.2.2.1
  have afterExterior:=actual.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,inv,moving,_finalRaw,aEcho,bEcho,_,_,_,readyA,readyB,_,_,_,_⟩:=receipt
  let x:=phaseSpliceView (texActualR6LaneEntryMaterial k) pack.cue
  let order:=texActualSelectedAllLaneOrderMaterial D hg hp ha hA hd hh hr E
  let comps:=fun (l:Fin k) neg=>texActualSelectedAllLaneComponentsMaterial ha0 hN hw ha hA hp hb hB hd hh hr D hg E l filler neg
  let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
  let prefixBank:=texActualSelectedDistinctHighAllLanePrefixTableMaterial hk order (fun l=>comps l false) (fun l=>comps l true) back
  let prefixOut:=run prefixBank (texActualFixedLanePrefixSeedMaterial x (k-1)) (texActualLaneClockMaterial cost (k-1+1))
  let localOut:=phaseSpliceView (texActualR6LaneEntryMaterial k) prefixOut
  have toA:ready.tapeA=localOut.tapeA:=readyA.trans aEcho
  have _toB:ready.tapeB=localOut.tapeB:=readyB.trans bEcho
  have mp:0<m:=Nat.two_pow_pos _
  have wide:6*m<K*m:=Nat.mul_lt_mul_of_pos_right (by omega) mp
  have firstA (i:Nat)(hi:i≤6*m):after.tapeA (A1+Int.ofNat i)=ready.tapeA (A1+Int.ofNat i):=by
    apply afterExterior
    intro j hj
    have small:i<K*m:=hi.trans_lt wide
    have h:Int.ofNat i<Int.ofNat (K*m):=Int.ofNat_lt.mpr small
    have nn:0≤Int.ofNat j:=Int.ofNat_le.mpr (Nat.zero_le _)
    change A1+Int.ofNat i≠A1+Int.ofNat (K*m)+Int.ofNat j
    exact ne_of_lt ((Int.add_lt_add_left h A1).trans_le (Int.le_add_of_nonneg_right nn))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [firstA i (by omega),toA]
    exact inv.short i hi
  · intro i hi
    rw [firstA i hi,toA]
    exact inv.cap hk i hi
  · intro i hOrd hLater t ht
    let j:=i-1
    have hj:j<2^scale-2:=by dsimp only [j]; omega
    have address:A1+Int.ofNat (i*(K*m)+t)=A2+Int.ofNat (j*(K*m)+t):=by
      have ji:i=1+j:=by dsimp only [j]; omega
      rw [ji,Nat.add_mul,Nat.one_mul]
      dsimp only [A2]
      simp only [Int.ofNat_eq_natCast,Int.natCast_add]
      omega
    have off:∀ v≤4*m,A1+Int.ofNat (i*(K*m)+t)≠A2+Int.ofNat v:=by
      intro v hv
      have mul:(2:Nat)*(K*m)≤i*(K*m):=Nat.mul_le_mul_right _ (by omega)
      have bound:K*m+v<i*(K*m)+t:=by omega
      have b:Int.ofNat (K*m+v)<Int.ofNat (i*(K*m)+t):=Int.ofNat_lt.mpr bound
      simp only [Int.ofNat_eq_natCast,Int.natCast_add] at b
      dsimp only [A2]
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [afterExterior _ off,toA,address]
    have bits:=moving.2.1 hk j hj t ht
    change texActualDetectorFixedShortRead hp ha hA (localOut.tapeA (A2+Int.ofNat (j*(K*m)+t)))=
      rulerTwoBits (decide (t=0)) (decide (t+1=m)) at bits
    rw [bits]
    exact rulerTwoBitsRead _ _

end TwoTapes.Physical.Preparation
