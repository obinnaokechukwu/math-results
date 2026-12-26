module
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailProducerMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual tail producer from the genuine named middle receipt. Exact advanced mark, D/W-left, physical A short/cap/origin and current high chart are transported on its very attained configuration, then the actual final four measured banks produce named local evidence. No arbitrary future tape. -/
theorem texActualInitialLaneTailFromMiddleProducerMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (beforeB reflectedB : Int→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (reflectedA : Int→Fin (TexActualSuccessShiftA p a))
    (A1 Dp mirror sign : Int) (K N m L q used : Nat) (Kroom : 8≤K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (room : Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)<mirror)
    (beforeMark : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (beforeB (Dp+Int.ofNat i))=decide (i=q))
    (wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<mirror → texEpochRecordLeftRead hg (beforeB z)=decide (z=Dp+Int.ofNat (4*L+1)))
    (reflectGuide : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflectedB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (beforeB z))
    (broadcastEcho : F.seed.tapeB=reflectedB)
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2)
      (F.seed.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0))
    (ink : ∀ j<N,∀ i<m,let w:=F.seed.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (reflectedA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0)
    (whole : ∀ j<N,∀ i<K*m,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (reflectedA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m))
    (navHeld : ∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (F.seed.tapeA z)=texActualMovingStageNavReadMaterial hN hw ha hA hp (reflectedA z))
    (origin : ∀ i≤(N+1)*(K*m),texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (F.seed.tapeA (A1+Int.ofNat i))=decide (i=0))
    (short : ∀ i<m,let w:=texActualDetectorFixedShortRead hp ha hA (F.seed.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (F.seed.tapeA (A1+Int.ofNat i))=decide (i=6*m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F beforeB A1 Dp mirror sign K m L ownsA ownsB) :
    let c:=phaseSpliceView (0:Fin 2) F.advanced
    ∃ j j2 : Nat,
    let width:=K*m
    let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler negative
    let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 c)
    let start:=if N=0∨used=0 then c.headB+Int.ofNat q
      else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion negative) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    let y:=run T seed paid
    let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexOriginalSharedFrameB p b) h0 hN hw ha hA hp G hg lane
    let clearSeed:=phaseSpliceView (0:Fin 6) y
    let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
    let z:=run clearTable clearSeed clearPaid
    let q2:=phaseSpliceView (0:Fin 2) z
    let trailing:=signedRulerAddress (q2.headB+Int.ofNat q) (texWindowTemplateBMotion (!negative)) (3*m)
    let W:=q2.headB+Int.ofNat (4*L+1)
    let stageTable:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative
    let stagePaid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
    let backPaid:=6*m+4*L+3
    let Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b):=
      ⟨c,T,paid,clearTable,clearPaid,stageTable,stagePaid,back,backPaid⟩
    TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB := by
  intro c
  have inA : c.headA=A1+Int.ofNat (K*m) := middle.highA
  have inB : c.headB=Dp := middle.highB
  have inEcho : c.tapeA=F.seed.tapeA := middle.highAEcho
  have two : 2*m≤L := by rw [layout]; exact Nat.mul_le_mul_right m (by omega)
  have qCap : q≤4*L := by omega
  have inMark (i : Nat) (h : i≤q) : texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (c.tapeB (Dp+Int.ofNat i))=decide (i=q) := by
    change texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane (F.advanced.tapeB (Dp+Int.ofNat i))=_
    unfold texActualSelectedIncomingReturnedMarkMaterial texActualFirstReturnBDataMaterial texActualFirstReturnBRecordBodyMaterial
    rw [middle.highStationRaw i (h.trans qCap)]
    exact beforeMark i h
  have inSentinel (j : Nat) (h : j≤N) : stationarySlotPayload (by decide : 0<2)
      (F.seed.tapeA (c.headA+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0) := by rw [inA]; exact sentinel j h
  have inInk (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) : let w:=F.seed.tapeA (c.headA+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
          (reflectedA (c.headA+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0 := by rw [inA]; exact ink j hj i hi
  have inWhole (j : Nat) (hj : j<N) (i : Nat) (hi : i<K*m) : rulerHighBit (unitRulerBits
      (texActualMovingStageNavReadMaterial hN hw ha hA hp
        (reflectedA (c.headA+Int.ofNat (j*(K*m)+i)))))=decide (i+1=K*m) := by rw [inA]; exact whole j hj i hi
  have inOrigin (i : Nat) (h : i≤(N+1)*(K*m)) : texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0) := by rw [inEcho]; exact origin i h
  have inShort (i : Nat) (h : i<m) : let w:=texActualDetectorFixedShortRead hp ha hA (c.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m) := by rw [inEcho]; exact short i h
  have inCap (i : Nat) (h : i≤6*m) : texEpochSlotOneWindowCap (c.tapeA (A1+Int.ofNat i))=decide (i=6*m) := by
    rw [inEcho]; exact cap i h
  have inW (i : Nat) (h : i<6*m) : texEpochRecordLeftRead hg (c.tapeB (Dp+Int.ofNat (4*L+1+i)))=decide (i=0) := by
    have address : Dp+Int.ofNat (4*L+1+i)=Dp+Int.ofNat (4*L+1)+Int.ofNat i := by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    rw [address]
    let W:=Dp+Int.ofNat (4*L+1)
    let z:=W+Int.ofNat i
    have low : W≤z := Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have top : z<mirror := (Int.add_le_add_left (Int.ofNat_le.mpr h.le) W).trans_lt room
    have reflectLeft : texEpochRecordLeftRead hg (reflectedB z)=texEpochRecordLeftRead hg (beforeB z) := by
      unfold texEpochRecordLeftRead
      rw [reflectGuide]
    have readIn : texEpochRecordLeftRead hg (c.tapeB z)=texEpochRecordLeftRead hg (F.signed.tapeB z) := (middle.highHeld z).2.1
    have eq : z=W ↔ i=0 := by dsimp [z]; omega
    change texEpochRecordLeftRead hg (c.tapeB z)=decide (i=0)
    calc
      _=texEpochRecordLeftRead hg (F.signed.tapeB z) := readIn
      _=texEpochRecordLeftRead hg (F.cleaned.tapeB z) := middle.signLeft z
      _=texEpochRecordLeftRead hg (reflectedB z) := congrArg (texEpochRecordLeftRead hg) ((middle.cleanExterior z (ne_of_lt top)).trans (congrFun broadcastEcho z))
      _=texEpochRecordLeftRead hg (beforeB z) := reflectLeft
      _=decide (z=W) := wLeft z low top
      _=decide (i=0) := decide_eq_decide.mpr eq
  have stationLease (z : Int) (lo : Dp≤z) (hi : z≤Dp+Int.ofNat (4*L)) : ownsB z∧writesB z := by
    apply parentB z lo
    exact hi.trans ((Int.add_le_add_left (Int.ofNat_le.mpr (show 4*L≤4*L+1 by omega)) Dp).trans
      (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))))
  exact texActualInitialLaneTailProducerMaterial h0 hN hw ha hA hp hd hh hr E lane G hg filler negative c rfl A1 Dp K N m L q used
    (by omega) mp Kroom layout lower upper fit inA inB inMark reflectedA F.seed.tapeA inEcho inSentinel inInk inWhole navHeld
    inOrigin middle.highChart middle.highStationLeft inShort inCap inW ownsA ownsB writesA writesB parentA stationLease parentB

end TwoTapes.Physical.Preparation
