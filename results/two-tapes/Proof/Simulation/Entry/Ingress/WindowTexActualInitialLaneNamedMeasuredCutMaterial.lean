module
public import WindowTexActualInitialLaneFrontReceiptMaterial
public import WindowTexActualInitialLaneMiddleReceiptMaterial
public import WindowTexActualInitialLaneTailReceiptMaterial
public import WindowTexActualSelectedLaneRawSignMeasuredAssemblyMaterial
public import WindowTexActualSignedLaneMeasuredBranchJoinMaterial

public import WindowTexActualInitialLaneNamedPaidClockMaterial
public import WindowTexActualInitialLaneNamedBranchJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Given the actual consecutive named front and middle traces (linked by the very
same reached broadcast configuration), construct the actual measured tail. The
only subsequent clocks are genuine existential clear/trailing coordinates. -/
theorem texActualInitialLaneNamedMeasuredCutMaterial {p a b k g r : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (filler : Fin g)
    (order : Table 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (comps : Bool→TexActualR6LaneSuffixComponentsMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (back : Table 8 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (rawSign : Table (19+k) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (c : Configuration 13 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (P : TexActualSelectedLaneSuffixClocksMaterial) (orderPaid : Nat)
    (A1 Dp Bc B0 mirror sign start trailing W : Int) (K N m L q used j j2 : Nat)
    (ownsA ownsB : Int→Prop)
    (positive : 0<P.reach ∧ 0<P.reflect ∧ 0<P.broadcast ∧ 0<P.cleanup ∧ 0<P.sign ∧
      0<P.high ∧ 0<P.advance ∧ 0<P.incoming ∧ 0<P.clear ∧ 0<P.stage ∧ 0<P.back) :
    let negative:=decide (q<2*L)
    let lastLane:=decide (lane.val+1=k)
    let C:=comps negative
    C.sign=cast (congrArg (fun n=>Table n (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
      (show 19+k=6+(8+(k+2))+3 by omega)) rawSign →
    let F : TexActualInitialLaneFrontTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨order,c,orderPaid,C.reach,P.reach,C.reflect,P.reflect,C.broadcast,P.broadcast⟩
    let cleanup:=phaseSpliceTable C.cleanup C.rewind (1:Fin 2) (0:Fin 2)
    let M : TexActualInitialLaneMiddleTraceMaterial k (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨F.broadcasted,cleanup,P.cleanup,rawSign,P.sign,C.toStationary,P.high,C.advance,P.advance⟩
    let Q : TexActualInitialLaneTailTraceMaterial (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b):=
      ⟨phaseSpliceView (0:Fin 2) M.advanced,C.incoming,P.incoming,C.clear,P.clear,C.stage,P.stage,back,P.back⟩
    TexActualInitialLaneFrontReceiptMaterial h0 hN hw ha hA hp hb hB hd hh hr hg E lane F
      A1 Dp Bc B0 K N m L q used ownsA ownsB →
    TexActualInitialLaneMiddleReceiptMaterial G hg negative lastLane M c.tapeB A1 Dp mirror sign K m L ownsA ownsB →
    TexActualInitialLaneTailReceiptMaterial hp hd hh hr G hg E lane filler negative Q
      A1 Dp start trailing W K N m L used j j2 ownsA ownsB →
    let suffixPaid:=((P.reach+(P.reflect+P.broadcast))+(P.cleanup+((P.sign+P.high)+P.advance)))+
      (P.incoming+((P.clear+P.stage)+P.back))
    let wholePaid:=orderPaid+suffixPaid
    let laneTable:=texActualSelectedDistinctHighSignedLaneTableMaterial order (comps false) (comps true) back
    let R:=run laneTable (phaseSpliceOldCfg (texActualR6LaneSuffixCountMaterial k)
      (phaseSpliceOldCfg (texActualR6LaneSuffixCountMaterial k) c))
    let finish:=R wholePaid
    (finish.state=texActualR6LaneForwardStopMaterial k∨finish.state=texActualR6LaneNegativeStopMaterial k) ∧
    (∀ t<wholePaid,(R t).state≠texActualR6LaneForwardStopMaterial k ∧ (R t).state≠texActualR6LaneNegativeStopMaterial k) ∧
    (∀ t≤wholePaid,ownsA (R t).headA∧ownsB (R t).headB) ∧
    wholePaid≤(7*K+2*(k+10)+2*k+114)*L ∧
    finish.tapeA=Q.returned.tapeA ∧ finish.tapeB=Q.returned.tapeB ∧ finish.headA=A1 ∧ finish.headB=Dp := by
  intro negative lastLane C signEq F cleanup M Q front middle tail suffixPaid wholePaid laneTable R finish
  have backCut : TexEpochMeasuredBankCut back Q.backSeed P.back 7 ownsA ownsB :=
    ⟨tail.backRun.1,congrArg Configuration.state tail.backRun.2.1,tail.backRun.2.2⟩
  obtain ⟨suffixCut,tailA,tailB,tailHeadA,tailHeadB⟩:=texActualSelectedLaneRawSignMeasuredAssemblyMaterial
    C back rawSign signEq F.reachSeed P ownsA ownsB positive front.reachCut front.reflectCut front.broadcastCut
    middle.cleanCut middle.signCut middle.highCut middle.advanceCut tail.incomingCut tail.clearCut tail.stageCut backCut
  let nMode:=texActualR6LaneSuffixCountMaterial k
  let launch : Fin nMode:=⟨0,by dsimp [nMode,texActualR6LaneSuffixCountMaterial]; omega⟩
  let stopMode : Fin nMode:=⟨nMode-1,by dsimp [nMode,texActualR6LaneSuffixCountMaterial]; omega⟩
  let forward:=texActualSelectedDistinctHighLaneSuffixTableMaterial (comps false) back
  let backward:=texActualSelectedDistinctHighLaneSuffixTableMaterial (comps true) back
  have pickTable : (if negative then backward else forward)=texActualSelectedDistinctHighLaneSuffixTableMaterial C back := by
    by_cases h : q<2*L
    · have yes : negative=true := decide_eq_true_eq.mpr h
      simp [C,forward,backward,yes]
    · have no : negative=false := decide_eq_false_iff_not.mpr h
      simp [C,forward,backward,no]
  have picked : if negative then F.ordered.state=12 else F.ordered.state=8∨F.ordered.state=10 := by
    by_cases h : q<2*L
    · have yes : negative=true := decide_eq_true_eq.mpr h
      have v : F.ordered.state=12 := by rw [front.hit,ite_eq_right (by omega : 2*L≠q),ite_eq_right (by omega : ¬2*L<q)]
      simpa [yes] using v
    · have no : negative=false := decide_eq_false_iff_not.mpr h
      have v : F.ordered.state=8∨F.ordered.state=10 := by
        by_cases eq : 2*L=q
        · exact Or.inl (front.hit.trans (ite_eq_left eq))
        · exact Or.inr (front.hit.trans (by rw [ite_eq_right eq,ite_eq_left (by omega : 2*L<q)]))
      simpa [no] using v
  have seedEq : phaseSpliceOldCfg 66 (phaseSpliceOldCfg (4+((6+(8+(k+2))+3)+8+4)) (phaseSpliceOldCfg 46 F.reachSeed))=
      phaseSpliceView launch F.ordered := rfl
  have chosenCut : TexEpochMeasuredBankCut (if negative then backward else forward) (phaseSpliceView launch F.ordered)
      suffixPaid stopMode ownsA ownsB := by rw [pickTable,←seedEq]; exact suffixCut
  have suffixPos : 0<suffixPaid := texActualInitialLaneNamedSuffixPositiveMaterial P positive.1
  obtain ⟨terminal,first,visits,endA,endB,endHeadA,endHeadB⟩:=
    texActualInitialLaneNamedBranchJoinMaterial order forward backward c orderPaid suffixPaid suffixPos ownsA ownsB
      negative front.early picked front.orderVisits chosenCut
  let selectedRun:=run (if negative then backward else forward) (phaseSpliceView launch F.ordered) suffixPaid
  have selectedEq : selectedRun=run (texActualSelectedDistinctHighLaneSuffixTableMaterial C back)
      (phaseSpliceOldCfg 66 (phaseSpliceOldCfg (4+((6+(8+(k+2))+3)+8+4)) (phaseSpliceOldCfg 46 F.reachSeed))) suffixPaid := by
    change run (if negative then backward else forward) (phaseSpliceView launch F.ordered) suffixPaid=_
    rw [pickTable,seedEq]
  have aFinal : finish.tapeA=Q.returned.tapeA := (show finish.tapeA=selectedRun.tapeA from endA).trans
    ((congrArg Configuration.tapeA selectedEq).trans tailA)
  have bFinal : finish.tapeB=Q.returned.tapeB := (show finish.tapeB=selectedRun.tapeB from endB).trans
    ((congrArg Configuration.tapeB selectedEq).trans tailB)
  have haFinal : finish.headA=Q.returned.headA := (show finish.headA=selectedRun.headA from endHeadA).trans
    ((congrArg Configuration.headA selectedEq).trans tailHeadA)
  have hbFinal : finish.headB=Q.returned.headB := (show finish.headB=selectedRun.headB from endHeadB).trans
    ((congrArg Configuration.headB selectedEq).trans tailHeadB)
  have clock : wholePaid≤(7*K+2*(k+10)+2*k+114)*L :=
    texActualInitialLaneNamedPaidClockMaterial P orderPaid K k L front.orderClock front.reachClock front.reflectClock
      front.broadcastClock middle.cleanClock middle.signClock middle.highClock middle.advanceClock tail.incomingClock
      tail.clearClock tail.stageClock tail.backClock
  exact ⟨terminal,first,visits,clock,aFinal,bFinal,haFinal.trans (congrArg Configuration.headA tail.backPose),
    hbFinal.trans (congrArg Configuration.headB tail.backPose)⟩

end TwoTapes.Physical.Preparation
