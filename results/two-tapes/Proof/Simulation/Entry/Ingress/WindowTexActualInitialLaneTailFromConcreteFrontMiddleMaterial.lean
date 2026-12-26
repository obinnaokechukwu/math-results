module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailFromMiddleProducerMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneTailFromConcreteFrontMiddleMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (negative lastLane : Bool)
    (F0 : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (F : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted)
    (A1 Dp Bc B0 mirror sign : Int) (K N m L q used : Nat) (Kroom : 8≤K) (mp : 0<m)
    (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (room : Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m)<mirror)
    (beforeMark : ∀ i≤q,texActualSelectedIncomingReturnedMarkMaterial hp hd hh hr hg E lane
      (F0.seed.tapeB (Dp+Int.ofNat i))=decide (i=q))
    (wLeft : ∀ z,Dp+Int.ofNat (4*L+1)≤z → z<mirror → texEpochRecordLeftRead hg (F0.seed.tapeB z)=decide (z=Dp+Int.ofNat (4*L+1)))
    (ownsA ownsB writesA writesB : Int→Prop)
    (parentA : ∀ i<K*L,ownsA (A1+Int.ofNat i)∧writesA (A1+Int.ofNat i))
    (parentB : ∀ z,Dp≤z → z≤Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m) → ownsB z∧writesB z)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB) :
    let c:=phaseSpliceView (0:Fin 2) F.advanced
    ∃ j j2 : Nat,
    let width:=K*m
    let T:=texActualSelectedIncoming24TableMaterial hN hw ha hA hp hd hh hr E lane hg filler negative
    let seed:=phaseSpliceOldCfg 5 (phaseSpliceOldCfg 17 c)
    let start:=if N=0∨used=0 then c.headB+Int.ofNat q
      else signedRulerAddress (c.headB+Int.ofNat q) (texWindowTemplateBMotion negative) (3*m+1)
    let paid:=q+1+(if N=0∨used=0 then 1 else 6*m+2)+(N*(width+3)+1)
    let y:=run T seed paid
    let clearTable:=texActualSelectedClearStationaryAndReturnA1TableMaterial (b:=TexFixedArithFullB p b) h0 hN hw ha hA hp G hg lane
    let clearSeed:=phaseSpliceView (0:Fin 6) y
    let clearPaid:=(4*L-j+1)+(4*L+1)+((N+1)*width+1)
    let z:=run clearTable clearSeed clearPaid
    let q2:=phaseSpliceView (0:Fin 2) z
    let trailing:=signedRulerAddress (q2.headB+Int.ofNat q) (texWindowTemplateBMotion (!negative)) (3*m)
    let W:=q2.headB+Int.ofNat (4*L+1)
    let stageTable:=texActualSelectedTrailingAndInitialWindowTableMaterial h0 hN hw ha hA hp hd hh hr E lane G hg negative
    let stagePaid:=(q+1)+6*m+1+(4*(6*m+1)+(4*L-j2+2))
    let back:=texEpochActualMirrorToStationaryLeftTable (a:=TexActualSuccessShiftA p a) (b:=TexFixedArithFullB p b) hg
    let backPaid:=6*m+4*L+3
    let Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨c,T,paid,clearTable,clearPaid,stageTable,stagePaid,back,backPaid⟩
    TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB := by
  have bFlagsAt (j : Nat) (h : j≤N) : stationarySlotPayload (by decide : 0<2)
      (F.seed.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m))))=(if j=N then (1:Fin 2) else 0) := by
    rw [same,←front.bA]
    exact front.bFlags j h
  have bInkAt (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) :
      let w:=F.seed.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
          (F0.reflected.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0 := by
    rw [same,←front.bA]
    exact front.bInk j hj i hi
  have bEcho : F.seed.tapeB=F0.reflected.tapeB := by rw [same]; exact front.bEcho
  have bNav (z : Int) : texActualMovingStageNavReadMaterial hN hw ha hA hp (F.seed.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (F0.reflected.tapeA z) := by rw [same]; exact front.bNav z
  have bOrigin (i : Nat) (h : i≤(N+1)*(K*m)) :
      texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp (F.seed.tapeA (A1+Int.ofNat i))=decide (i=0) := by
    rw [same]
    exact front.bOrigin i h
  have bShort (i : Nat) (h : i<m) : let w:=texActualDetectorFixedShortRead hp ha hA (F.seed.tapeA (A1+Int.ofNat i))
      rulerLowBit w=decide (i=0) ∧ rulerHighBit w=decide (i+1=m) := by
    rw [same]
    exact front.bShortNow i h
  have bCap (i : Nat) (h : i≤6*m) : texEpochSlotOneWindowCap (F.seed.tapeA (A1+Int.ofNat i))=decide (i=6*m) := by
    rw [same]
    exact front.bCapNow i h
  exact texActualInitialLaneTailFromMiddleProducerMaterial h0 hN hw ha hA hp hd hh hr G hg E lane filler
    negative lastLane F F0.seed.tapeB F0.reflected.tapeB F0.reflected.tapeA A1 Dp mirror sign K N m L q used
    Kroom mp layout lower upper fit room beforeMark wLeft front.rGuide bEcho bFlagsAt bInkAt front.rWhole bNav bOrigin bShort bCap
    ownsA ownsB writesA writesB parentA parentB middle

end TwoTapes.Physical.Preparation
