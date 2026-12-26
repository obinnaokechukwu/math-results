module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial
public import WindowTexActualInitialLaneFinalSelectedDataMaterial
public import WindowTexActualInitialLaneOtherDataCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedFinalDataMaterial {p a b k g r : Nat}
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
    (Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (same : F.seed=F0.broadcasted) (tailSame : Q.seed=phaseSpliceView (0:Fin 2) F.advanced)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (front : TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F0
      A1 Dp Bc B0 K N m L q used ownsA ownsB)
    (middle : TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane F F0.seed.tapeB A1 Dp mirror sign K m L ownsA ownsB)
    (tail : TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB)
    (Kroom : 8≤K) (mp : 0<m) (layout : L=(N+2)*m) (lower : 2*L≤q+m) (upper : q≤2*L+m) (fit : used≤m)
    (startEq : start=(if N=0∨used=0 then Dp+Int.ofNat q
      else signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion negative) (3*m+1)))
    (trailingEq : trailing=signedRulerAddress (Dp+Int.ofNat q) (texWindowTemplateBMotion (!negative)) (3*m))
    (WEq : W=Dp+Int.ofNat (4*L+1)) :
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (Q.returned.tapeA z) l=texEpochIncomingSlotDatum hp E (F0.seed.tapeA z) l) ∧
    (∀ l≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (Q.returned.tapeB z)) l=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB z)) l) ∧
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum hp E (Q.returned.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB (texWindowTemplateBAddress negative start (j*used+i)))) lane).1,true)
      else (filler,false)) ∧
    (∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (Q.returned.tapeB (W+Int.ofNat i))) lane=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB (texWindowTemplateBAddress negative trailing i))) lane) ∧
    (∀ i≤4*L,texEpochLaneGuideRead G hg (Q.returned.tapeB (Dp+Int.ofNat i)) lane.castSucc=decide (Dp+Int.ofNat i=trailing)) := by
  have highEcho : Q.seed.tapeA=F0.broadcasted.tapeA := by
    rw [tailSame]
    exact middle.highAEcho.trans (congrArg Configuration.tapeA same)
  have inletA : Q.seed.headA=A1+Int.ofNat (K*m) := by rw [tailSame]; exact middle.highA
  have seedB : Q.seed.tapeB=F.advanced.tapeB := by rw [tailSame]; rfl
  have finalAEcho : Q.returned.tapeA=Q.staged.tapeA := congrArg Configuration.tapeA tail.backPose
  have finalBEcho : Q.returned.tapeB=Q.staged.tapeB := congrArg Configuration.tapeB tail.backPose
  have cleanEq : F.seed.tapeB=F0.reflected.tapeB := by rw [same]; exact front.bEcho
  have cleanRaw (z : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (F.cleaned.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (F0.reflected.tapeB z) := by
    rw [←cleanEq]; exact middle.cleanRaw z
  have clearRaw (z : Int) : stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (F.advanced.tapeB z) := by rw [←seedB]; exact (tail.clearHeld z).1
  have incomingOther (l : Fin k) (ne : l≠lane) (z : Int) : texEpochIncomingSlotDatum hp E (Q.incomingOut.tapeA z) l=
      texEpochIncomingSlotDatum hp E (F0.broadcasted.tapeA z) l := by
    rw [←highEcho]; exact tail.incomingOther l ne z
  have stageOther (l : Fin k) (ne : l≠lane) (z : Int) : texEpochIncomingSlotDatum hp E (Q.staged.tapeA z) l=
      texEpochIncomingSlotDatum hp E (Q.incomingOut.tapeA z) l := by
    rw [←tail.clearAEcho]; exact tail.stageOtherA l ne z
  obtain ⟨otherA,otherB⟩:=texActualInitialLaneOtherDataCustodyMaterial hp hd hh hr E hg lane
    F0.seed.tapeA F0.ordered.tapeA F0.reflected.tapeA F0.broadcasted.tapeA Q.incomingOut.tapeA Q.staged.tapeA Q.returned.tapeA
    F0.seed.tapeB F0.reflected.tapeB F.cleaned.tapeB F.signed.tapeB F.advanced.tapeB Q.cleared.tapeB Q.staged.tapeB Q.returned.tapeB
    front.oOther front.rRaw front.bOther incomingOther stageOther finalAEcho front.rOther cleanRaw middle.signRaw
    (fun z=>(middle.highHeld z).1) clearRaw tail.stageOtherB finalBEcho
  have inletRaw (i : Nat) (h : i≤4*L) : stationarySlotOld (texEpochRecordGuidePos hg) (Q.seed.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB (Dp+Int.ofNat i)) := by
    rw [seedB]; exact middle.highStationRaw i h
  have clearStationRaw (i : Nat) (h : i≤4*L) : stationarySlotOld (texEpochRecordGuidePos hg) (Q.cleared.tapeB (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (F0.seed.tapeB (Dp+Int.ofNat i)) := (tail.clearHeld _).1.trans (inletRaw i h)
  have stageAExt (z : Int) (h : ∀ i≤6*m,z≠A1+Int.ofNat i) : Q.staged.tapeA z=Q.cleared.tapeA z :=
    tail.stageExteriorA z (fun i hi=>by rw [tail.clearA]; exact h i hi)
  have currentDatum (j : Nat) (hj : j<N) (i : Nat) (hi : i<m) : texEpochIncomingSlotDatum hp E
      (Q.incomingOut.tapeA (A1+Int.ofNat (K*m)+Int.ofNat (j*(K*m)+i))) lane=
      if i<used then ((texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (Q.seed.tapeB (texWindowTemplateBAddress negative start (j*used+i)))) lane).1,true) else (filler,false) := by
    rw [←inletA]; exact tail.incomingDatum j hj i hi
  have sourceFlag (i : Nat) (h : i≤4*L) : texEpochLaneGuideRead G hg (Q.staged.tapeB (Dp+Int.ofNat i)) lane.castSucc=
      decide (Dp+Int.ofNat i=trailing) := by rw [←tail.clearB]; exact tail.stageFlag i h
  have selected := texActualInitialLaneFinalSelectedDataMaterial hp hd hh hr E lane G hg filler negative
    A1 Dp K N m L q used Kroom mp layout lower upper fit Q.incomingOut.tapeA Q.cleared.tapeA Q.staged.tapeA Q.returned.tapeA
    F0.seed.tapeB Q.seed.tapeB Q.cleared.tapeB Q.staged.tapeB Q.returned.tapeB
  have result := selected (by rw [←startEq]; exact currentDatum) tail.clearAEcho stageAExt finalAEcho inletRaw clearStationRaw
    (by rw [←WEq,←trailingEq]; exact tail.stageWindow) (by rw [←trailingEq]; exact sourceFlag) finalBEcho
  rw [←startEq,←trailingEq,←WEq] at result
  exact ⟨otherA,otherB,result⟩

end TwoTapes.Physical.Preparation
