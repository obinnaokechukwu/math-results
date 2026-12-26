module
public import WindowTexActualSelectedAllLaneDistinctHighFactoryMaterial
public import WindowTexActualMeasuredThreeBankAssociationMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Ghost prices of the actual measured local cuts; never a
runtime field or part of the literal controller. -/
structure TexActualSelectedLaneSuffixClocksMaterial where
  reach : Nat
  reflect : Nat
  broadcast : Nat
  cleanup : Nat
  sign : Nat
  high : Nat
  advance : Nat
  incoming : Nat
  clear : Nat
  stage : Nat
  back : Nat

/-- Exact original parenthesized literal selected signed suffix
assembly, using the distinct early stationary-high author and
unchanged final back. Every next cut starts on the actual attained
previous physical configuration. This is measured composition of
real local receipts, not a claim those receipts exist without
their genuine physical chart proofs. -/
theorem texActualSelectedLaneSuffixMeasuredAssemblyMaterial {k a b : Nat}
    (C : TexActualR6LaneSuffixComponentsMaterial k a b) (back : Table 8 a b)
    (c : Configuration 4 a b) (P : TexActualSelectedLaneSuffixClocksMaterial)
    (ownsA ownsB : Int→Prop)
    (positive : 0<P.reach ∧ 0<P.reflect ∧ 0<P.broadcast ∧ 0<P.cleanup ∧ 0<P.sign ∧
      0<P.high ∧ 0<P.advance ∧ 0<P.incoming ∧ 0<P.clear ∧ 0<P.stage ∧ 0<P.back) :
    let sn:=6+(8+(k+2))+3
    let signStop : Fin sn:=⟨sn-1,by dsimp [sn]; omega⟩
    let signZero : Fin sn:=⟨0,by dsimp [sn]; omega⟩
    let cleanup:=phaseSpliceTable C.cleanup C.rewind (1:Fin 2) (0:Fin 2)
    let reachOut:=run C.reach c P.reach
    let reflectSeed:=phaseSpliceView (0:Fin 36) reachOut
    let reflectOut:=run C.reflect reflectSeed P.reflect
    let broadcastSeed:=phaseSpliceView (0:Fin 10) reflectOut
    let broadcastOut:=run C.broadcast broadcastSeed P.broadcast
    let cleanupSeed:=phaseSpliceView (0:Fin 4) broadcastOut
    let cleanupOut:=run cleanup cleanupSeed P.cleanup
    let signSeed:=phaseSpliceView signZero cleanupOut
    let signOut:=run C.sign signSeed P.sign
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
    TexEpochMeasuredBankCut C.sign signSeed P.sign signStop ownsA ownsB →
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
  intro sn signStop signZero cleanup reachOut reflectSeed reflectOut broadcastSeed broadcastOut cleanupSeed cleanupOut
    signSeed signOut highSeed highOut advanceSeed advanceOut incomingSeed incomingOut clearSeed clearOut
    stageSeed stageOut backSeed backOut cutReach cutReflect cutBroadcast cutCleanup cutSign cutHigh cutAdvance cutIncoming
    cutClear cutStage cutBack frontPaid middlePaid tailPaid paid seed T terminal
  obtain ⟨pReach,pReflect,pBroadcast,pCleanup,pSign,pHigh,pAdvance,pIncoming,pClear,pStage,pBack⟩:=positive
  let RBank:=phaseSpliceTable C.reflect C.broadcast (35:Fin 36) (0:Fin 10)
  let front:=phaseSpliceTable C.reach RBank (3:Fin 4) (0:Fin 46)
  let frontSeed:=phaseSpliceOldCfg 46 c
  let frontOut:=run front frontSeed frontPaid
  obtain ⟨frontCut,frontEnd⟩:=texActualMeasuredThreeBankRightMaterial C.reach C.reflect C.broadcast c
    P.reach P.reflect P.broadcast 3 0 35 0 9 ownsA ownsB cutReach cutReflect cutBroadcast pReflect pBroadcast
  let signHigh:=phaseSpliceTable C.sign C.toStationary signStop (0:Fin 8)
  let hStop : Fin (sn+8):=⟨sn+8-1,by omega⟩
  let signReturn:=phaseSpliceTable signHigh C.advance hStop (0:Fin 4)
  let srSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 8 signSeed)
  let srPaid:=(P.sign+P.high)+P.advance
  obtain ⟨srCutRaw,srEndRaw⟩:=texActualMeasuredThreeBankLeftMaterial C.sign C.toStationary C.advance signSeed
    P.sign P.high P.advance signStop 0 7 0 3 ownsA ownsB cutSign cutHigh cutAdvance pHigh pAdvance
  have hEq : phaseSpliceNewMode sn (7:Fin 8)=hStop := by
    apply Fin.ext
    change sn+7=sn+8-1
    omega
  rw [hEq] at srCutRaw srEndRaw
  have srView : srSeed=phaseSpliceView (⟨0,by omega⟩ : Fin (sn+8+4)) cleanupOut := rfl
  have srCut : TexEpochMeasuredBankCut signReturn (phaseSpliceView (⟨0,by omega⟩ : Fin (sn+8+4)) cleanupOut)
      srPaid (phaseSpliceNewMode (sn+8) (3:Fin 4)) ownsA ownsB := by
    rw [←srView]
    exact srCutRaw
  let middle:=phaseSpliceTable cleanup signReturn (3:Fin 4) (⟨0,by omega⟩ : Fin (sn+8+4))
  let middleSeed:=phaseSpliceOldCfg (sn+8+4) cleanupSeed
  let middleOut:=run middle middleSeed middlePaid
  obtain ⟨middleCut,middleEnd⟩:=texEpochMeasuredBankAppend cleanup signReturn cleanupSeed P.cleanup srPaid
    3 (⟨0,by omega⟩ : Fin (sn+8+4)) (phaseSpliceNewMode (sn+8) (3:Fin 4)) ownsA ownsB
      cutCleanup srCut (by dsimp [srPaid]; omega)
  have midEnd : middleOut=phaseSpliceNewCfg 4 (phaseSpliceNewCfg (sn+8) advanceOut) := by
    have h : middleOut=phaseSpliceNewCfg 4 (run signReturn (phaseSpliceView (⟨0,by omega⟩ : Fin (sn+8+4)) cleanupOut) srPaid) := middleEnd
    rw [h,←srView]
    exact congrArg (phaseSpliceNewCfg 4) srEndRaw
  let clearStage:=phaseSpliceTable C.clear C.stage (5:Fin 6) (0:Fin 28)
  let tailInner:=phaseSpliceTable clearStage back (33:Fin 34) (0:Fin 8)
  let tiSeed:=phaseSpliceOldCfg 8 (phaseSpliceOldCfg 28 clearSeed)
  let tiPaid:=(P.clear+P.stage)+P.back
  obtain ⟨tiCutRaw,tiEndRaw⟩:=texActualMeasuredThreeBankLeftMaterial C.clear C.stage back clearSeed
    P.clear P.stage P.back 5 0 27 0 7 ownsA ownsB cutClear cutStage cutBack pStage pBack
  have tiView : tiSeed=phaseSpliceView (0:Fin 42) incomingOut := rfl
  have tiCut : TexEpochMeasuredBankCut tailInner (phaseSpliceView (0:Fin 42) incomingOut)
      tiPaid (phaseSpliceNewMode 34 (7:Fin 8)) ownsA ownsB := by
    rw [←tiView]
    exact tiCutRaw
  let tail:=phaseSpliceTable C.incoming tailInner (23:Fin 24) (0:Fin 42)
  let tailSeed:=phaseSpliceOldCfg 42 incomingSeed
  let tailOut:=run tail tailSeed tailPaid
  obtain ⟨tailCut,tailEnd⟩:=texEpochMeasuredBankAppend C.incoming tailInner incomingSeed P.incoming tiPaid
    23 0 (phaseSpliceNewMode 34 (7:Fin 8)) ownsA ownsB cutIncoming tiCut (by dsimp [tiPaid]; omega)
  have tailEnd' : tailOut=phaseSpliceNewCfg 24 (phaseSpliceNewCfg 34 backOut) := by
    have h : tailOut=phaseSpliceNewCfg 24 (run tailInner (phaseSpliceView (0:Fin 42) incomingOut) tiPaid) := tailEnd
    rw [h,←tiView]
    exact congrArg (phaseSpliceNewCfg 24) tiEndRaw
  let midLaunch : Fin (4+(sn+8+4)):=⟨0,by omega⟩
  have frontEnd' : frontOut=phaseSpliceNewCfg 4 (phaseSpliceNewCfg 36 broadcastOut) := frontEnd
  have middleView : middleSeed=phaseSpliceView midLaunch frontOut := by
    unfold middleSeed cleanupSeed
    rw [frontEnd']
    rfl
  have midCut' : TexEpochMeasuredBankCut middle (phaseSpliceView midLaunch frontOut) middlePaid
      (phaseSpliceNewMode 4 (phaseSpliceNewMode (sn+8) (3:Fin 4))) ownsA ownsB := by
    rw [←middleView]; exact middleCut
  let midOut':=run middle (phaseSpliceView midLaunch frontOut) middlePaid
  have eqMid : midOut'=middleOut := by unfold midOut' middleOut; rw [←middleView]
  have tailView : tailSeed=phaseSpliceView (0:Fin 66) midOut' := by
    unfold tailSeed incomingSeed
    rw [eqMid,midEnd]
    rfl
  have tailCut' : TexEpochMeasuredBankCut tail (phaseSpliceView (0:Fin 66) midOut') tailPaid
      (phaseSpliceNewMode 24 (phaseSpliceNewMode 34 (7:Fin 8))) ownsA ownsB := by
    rw [←tailView]; exact tailCut
  have frontCut' : TexEpochMeasuredBankCut front frontSeed frontPaid 49 ownsA ownsB := frontCut
  obtain ⟨fullCut,fullEnd⟩:=texActualMeasuredThreeBankLeftMaterial front middle tail frontSeed
    frontPaid middlePaid tailPaid (49:Fin 50) midLaunch
    (phaseSpliceNewMode 4 (phaseSpliceNewMode (sn+8) (3:Fin 4))) (0:Fin 66)
    (phaseSpliceNewMode 24 (phaseSpliceNewMode 34 (7:Fin 8))) ownsA ownsB
    frontCut' midCut' tailCut' (by dsimp [middlePaid]; omega) (by dsimp [tailPaid]; omega)
  have midStopEq : phaseSpliceNewMode 50 (phaseSpliceNewMode 4 (phaseSpliceNewMode (sn+8) (3:Fin 4)))=
      (⟨50+(4+(sn+8+4))-1,by omega⟩ : Fin (50+(4+(sn+8+4)))) := by
    apply Fin.ext
    change 50+(4+(sn+8+3))=50+(4+(sn+8+4))-1
    omega
  rw [midStopEq] at fullCut fullEnd
  have terminalEq : phaseSpliceNewMode (50+(4+(sn+8+4))) (phaseSpliceNewMode 24 (phaseSpliceNewMode 34 (7:Fin 8)))=terminal := by
    apply Fin.ext
    change 50+(4+(sn+8+4))+(24+(34+7))=50+(4+(sn+8+4))+66-1
    omega
  rw [terminalEq] at fullCut
  have exactEnd : run T seed paid=phaseSpliceNewCfg (50+(4+(sn+8+4))) tailOut := by
    have h : run T seed paid=phaseSpliceNewCfg (50+(4+(sn+8+4)))
      (run tail (phaseSpliceView (0:Fin 66) midOut') tailPaid) := fullEnd
    rw [h,←tailView]
  rw [exactEnd,tailEnd']
  exact ⟨fullCut,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
