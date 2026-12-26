module
public import WindowTexActualSelectedLaneSuffixMeasuredAssemblyMaterial
public import WindowTexActualMeasuredBankWidthCastViewMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact literal selected suffix from eleven actual local cuts, including measured original 19+k sign and its expression-equal original cast. The following physical configurations are preserved by equality of attained views. -/
theorem texActualSelectedLaneRawSignMeasuredAssemblyMaterial {k a b : Nat}
    (C : TexActualR6LaneSuffixComponentsMaterial k a b) (back : Table 8 a b)
    (rawSign : Table (19+k) a b)
    (signEq : C.sign=cast (congrArg (fun n=>Table n a b) (show 19+k=6+(8+(k+2))+3 by omega)) rawSign)
    (c : Configuration 4 a b) (P : TexActualSelectedLaneSuffixClocksMaterial)
    (ownsA ownsB : Int→Prop)
    (positive : 0<P.reach ∧ 0<P.reflect ∧ 0<P.broadcast ∧ 0<P.cleanup ∧ 0<P.sign ∧
      0<P.high ∧ 0<P.advance ∧ 0<P.incoming ∧ 0<P.clear ∧ 0<P.stage ∧ 0<P.back) :
    let sn:=6+(8+(k+2))+3
    let cleanup:=phaseSpliceTable C.cleanup C.rewind (1:Fin 2) (0:Fin 2)
    let reachOut:=run C.reach c P.reach
    let reflectSeed:=phaseSpliceView (0:Fin 36) reachOut
    let reflectOut:=run C.reflect reflectSeed P.reflect
    let broadcastSeed:=phaseSpliceView (0:Fin 10) reflectOut
    let broadcastOut:=run C.broadcast broadcastSeed P.broadcast
    let cleanupSeed:=phaseSpliceView (0:Fin 4) broadcastOut
    let cleanupOut:=run cleanup cleanupSeed P.cleanup
    let rawZero : Fin (19+k):=⟨0,by omega⟩
    let rawStop : Fin (19+k):=⟨19+k-1,by omega⟩
    let signSeed:=phaseSpliceView rawZero cleanupOut
    let signOut:=run rawSign signSeed P.sign
    let highSeed:=phaseSpliceView (0:Fin 8) signOut
    let highOut:=run C.toStationary highSeed P.high
    let advanceSeed:=phaseSpliceView (0:Fin 4) highOut
    let advanceOut:=run C.advance advanceSeed P.advance
    let incomingSeed:=phaseSpliceView (0:Fin 24) advanceOut
    let incomingOut:=run C.incoming incomingSeed P.incoming
    let clearSeed:=phaseSpliceView (0:Fin 6) incomingOut
    let clearOut:=run C.clear clearSeed P.clear
    let stageSeed:=phaseSpliceView (0:Fin 28) clearOut
    let stageOut:=run C.stage stageSeed P.stage
    let backSeed:=phaseSpliceView (0:Fin 8) stageOut
    let backOut:=run back backSeed P.back
    TexEpochMeasuredBankCut C.reach c P.reach 3 ownsA ownsB →
    TexEpochMeasuredBankCut C.reflect reflectSeed P.reflect 35 ownsA ownsB →
    TexEpochMeasuredBankCut C.broadcast broadcastSeed P.broadcast 9 ownsA ownsB →
    TexEpochMeasuredBankCut cleanup cleanupSeed P.cleanup 3 ownsA ownsB →
    TexEpochMeasuredBankCut rawSign signSeed P.sign rawStop ownsA ownsB →
    TexEpochMeasuredBankCut C.toStationary highSeed P.high 7 ownsA ownsB →
    TexEpochMeasuredBankCut C.advance advanceSeed P.advance 3 ownsA ownsB →
    TexEpochMeasuredBankCut C.incoming incomingSeed P.incoming 23 ownsA ownsB →
    TexEpochMeasuredBankCut C.clear clearSeed P.clear 5 ownsA ownsB →
    TexEpochMeasuredBankCut C.stage stageSeed P.stage 27 ownsA ownsB →
    TexEpochMeasuredBankCut back backSeed P.back 7 ownsA ownsB →
    let frontPaid:=P.reach+(P.reflect+P.broadcast)
    let middlePaid:=P.cleanup+((P.sign+P.high)+P.advance)
    let tailPaid:=P.incoming+((P.clear+P.stage)+P.back)
    let paid:=(frontPaid+middlePaid)+tailPaid
    let seed:=phaseSpliceOldCfg 66 (phaseSpliceOldCfg (4+(sn+8+4)) (phaseSpliceOldCfg 46 c))
    let T:=texActualSelectedDistinctHighLaneSuffixTableMaterial C back
    let terminal : Fin (texActualR6LaneSuffixCountMaterial k):=⟨texActualR6LaneSuffixCountMaterial k-1,by unfold texActualR6LaneSuffixCountMaterial; omega⟩
    TexEpochMeasuredBankCut T seed paid terminal ownsA ownsB ∧
    (run T seed paid).tapeA=backOut.tapeA ∧ (run T seed paid).tapeB=backOut.tapeB ∧
    (run T seed paid).headA=backOut.headA ∧ (run T seed paid).headB=backOut.headB := by
  intro sn cleanup reachOut reflectSeed reflectOut broadcastSeed broadcastOut cleanupSeed cleanupOut
    rawZero rawStop signSeed signOut highSeed highOut advanceSeed advanceOut incomingSeed incomingOut clearSeed clearOut
    stageSeed stageOut backSeed backOut cutReach cutReflect cutBroadcast cutCleanup cutSign cutHigh cutAdvance cutIncoming
    cutClear cutStage cutBack frontPaid middlePaid tailPaid paid seed T terminal
  let signStop : Fin sn:=⟨sn-1,by dsimp [sn]; omega⟩
  let signZero : Fin sn:=⟨0,by dsimp [sn]; omega⟩
  have eq : 19+k=sn := by dsimp [sn]; omega
  have sameSign : C.sign=cast (congrArg (fun n=>Table n a b) eq) rawSign := signEq
  have launchEq : Fin.cast eq rawZero=signZero := by apply Fin.ext; rfl
  have stopEq : Fin.cast eq rawStop=signStop := by
    apply Fin.ext
    change 19+k-1=sn-1
    omega
  obtain ⟨signCut,viewHeld⟩:=texActualMeasuredBankWidthCastViewMaterial eq rawSign cleanupOut rawZero rawStop P.sign ownsA ownsB cutSign
  have castCut : TexEpochMeasuredBankCut C.sign (phaseSpliceView signZero cleanupOut) P.sign signStop ownsA ownsB := by
    rw [sameSign,←launchEq,←stopEq]
    exact signCut
  have viewEq : phaseSpliceView (0:Fin 8) (run C.sign (phaseSpliceView signZero cleanupOut) P.sign)=highSeed := by
    rw [sameSign,←launchEq]
    exact viewHeld 8 P.sign 0
  have hCut : TexEpochMeasuredBankCut C.toStationary
      (phaseSpliceView (0:Fin 8) (run C.sign (phaseSpliceView signZero cleanupOut) P.sign)) P.high 7 ownsA ownsB := by
    rw [viewEq]
    exact cutHigh
  let hOut:=run C.toStationary (phaseSpliceView (0:Fin 8) (run C.sign (phaseSpliceView signZero cleanupOut) P.sign)) P.high
  have hEq : hOut=highOut := congrArg (fun c=>run C.toStationary c P.high) viewEq
  let aOut:=run C.advance (phaseSpliceView (0:Fin 4) hOut) P.advance
  have aEq : aOut=advanceOut := congrArg (fun x=>run C.advance (phaseSpliceView (0:Fin 4) x) P.advance) hEq
  let iOut:=run C.incoming (phaseSpliceView (0:Fin 24) aOut) P.incoming
  have iEq : iOut=incomingOut := congrArg (fun x=>run C.incoming (phaseSpliceView (0:Fin 24) x) P.incoming) aEq
  let cOut:=run C.clear (phaseSpliceView (0:Fin 6) iOut) P.clear
  have cEq : cOut=clearOut := congrArg (fun x=>run C.clear (phaseSpliceView (0:Fin 6) x) P.clear) iEq
  let sOut:=run C.stage (phaseSpliceView (0:Fin 28) cOut) P.stage
  have sEq : sOut=stageOut := congrArg (fun x=>run C.stage (phaseSpliceView (0:Fin 28) x) P.stage) cEq
  have aCut : TexEpochMeasuredBankCut C.advance (phaseSpliceView (0:Fin 4) hOut) P.advance 3 ownsA ownsB := by rw [hEq]; exact cutAdvance
  have iCut : TexEpochMeasuredBankCut C.incoming (phaseSpliceView (0:Fin 24) aOut) P.incoming 23 ownsA ownsB := by rw [aEq]; exact cutIncoming
  have cCut : TexEpochMeasuredBankCut C.clear (phaseSpliceView (0:Fin 6) iOut) P.clear 5 ownsA ownsB := by rw [iEq]; exact cutClear
  have sCut : TexEpochMeasuredBankCut C.stage (phaseSpliceView (0:Fin 28) cOut) P.stage 27 ownsA ownsB := by rw [cEq]; exact cutStage
  have bCut : TexEpochMeasuredBankCut back (phaseSpliceView (0:Fin 8) sOut) P.back 7 ownsA ownsB := by rw [sEq]; exact cutBack
  obtain ⟨whole,tapeA,tapeB,headA,headB⟩:=texActualSelectedLaneSuffixMeasuredAssemblyMaterial C back c P ownsA ownsB positive
    cutReach cutReflect cutBroadcast cutCleanup castCut hCut aCut iCut cCut sCut bCut
  have endEq : run back (phaseSpliceView (0:Fin 8) sOut) P.back=backOut := by rw [sEq]
  exact ⟨whole,tapeA.trans (congrArg Configuration.tapeA endEq),tapeB.trans (congrArg Configuration.tapeB endEq),
    headA.trans (congrArg Configuration.headA endEq),headB.trans (congrArg Configuration.headB endEq)⟩

end TwoTapes.Physical.Preparation
