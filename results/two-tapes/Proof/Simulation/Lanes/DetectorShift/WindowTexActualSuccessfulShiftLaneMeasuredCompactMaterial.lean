module
public import WindowTexOriginalActualSuccessfulShiftPrefix
public import WindowTexOriginalActualSuccessfulShiftMiddle
public import WindowTexOriginalActualSuccessfulShiftTail
import WindowTexActualSuccessfulShiftFirstHalfMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured actual selected shift on the one literal 73-mode
table. The physical prefix, stage author, retained/saved read
and full-value deposit consume one another's exact attained
configurations. No shifted logical chart is a hypothesis. -/
theorem texActualSuccessfulShiftLaneMeasuredCompactMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightFactor : ∀ x y,stationarySlotOld (texEpochRecordGuidePos hg) x=stationarySlotOld (texEpochRecordGuidePos hg) y→parentRight x=parentRight y)
    (c : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (Aj W Bc : Int) (m used n K : Nat) (mp : 0<m) (fit : used≤m) (np : 10≤n) (Kp : 8≤K)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m)) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (prefixChart : ∀ i<m,let w:=c.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used) ∧ shortHigh w=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,let y:=c.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (c.tapeB z)=decide (z=Bc-1))
    (wallChart : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T:=texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB
    let pPaid:=(6*m+1)+m+1+(((Bc-1)-(W+Int.ofNat used)).toNat+1+1+1)
    let mPaid:=6*(m+m)+1+(7*m+1+m+1)+1+(((Bc-2)-(W+Int.ofNat used)).toNat+1+1)
    let span:=6*m-used
    let S:=W+Int.ofNat (7*m+1)
    let tPaid:=((span+1)+(m+2)+used)+((1+6*m+1)+((S+Int.ofNat (used-1)-(W+Int.ofNat (6*m))).toNat+1+(6*m+1))+(6*m+1)+(7*m+1))
    let paid:=pPaid+mPaid+tPaid
    let R:=run T c
    let y:=R paid
    TexOriginalMeasuredWriteBank T c paid y ownsA ownsB ∧ y.state=texOriginalActualSuccessfulShiftLaneStop ∧
    y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i<used,texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane=
      ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane).1,true)) ∧
    (∀ i<m,(texEpochIncomingSlotDatum hp E (y.tapeA (Aj+Int.ofNat i)) lane).2=decide (i<used)) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (y.tapeB (W+Int.ofNat i))) lane=
      if i≤span then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (W+Int.ofNat (used+i)))) lane
      else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (S+Int.ofNat (i-(span+1))))) lane).1,false)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ z,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ v,texEpochRecordLeftRead hg (y.tapeB v)=texEpochRecordLeftRead hg (c.tapeB v)) ∧
    (∀ v j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB v) j=texEpochLaneGuideRead D hg (c.tapeB v) j) ∧
    (∀ v,W≤v→v≤W+Int.ofNat (6*m)→texEpochLaneGuideRead D hg (y.tapeB v) lane.castSucc=false) ∧
    paid≤(2*n+82)*m := by
  intro T pPaid mPaid span S tPaid paid R y
  let a12:=texActualShiftLanePrefix12Material hp hd hh hr hg D E lane shortHigh parentRight
  let middle:=texActualShiftLaneMiddle38Material (p:=p) (a:=a) (b:=b) D hg lane slotLow shortHigh highB lowB
  let tail:=texActualShiftLaneTail23Material hp hd hh hr hg D E lane slotLow
  let a50:=phaseSpliceTable a12 middle (11:Fin 12) (0:Fin 38)
  let c2:=phaseSpliceView (0:Fin 2) c
  let pSeed:=phaseSpliceOldCfg 6 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c2))
  let pOut:=run a12 pSeed pPaid
  let mxSeed:=phaseSpliceView (0:Fin 38) pOut
  let mOut:=run middle mxSeed mPaid
  let z:=phaseSpliceView (0:Fin 3) (phaseSpliceNewCfg 12 mOut)
  obtain ⟨joinM,mMode,mA,mB,mCap,zEmit,zValid,zOtherA,zRawA,zRawB,zLeft,zOtherGuide,zCleared,zOffB,pBound,mBound⟩ :=
    texActualSuccessfulShiftFirstHalfMaterial hp hd hh hr hg hA D E lane slotLow shortHigh parentRight highB lowB
      lowOld highOld lowRaw highRaw rightFactor c Aj W Bc m used n K mp fit np Kp atA atB layout
      prefixChart lowChart bChart zeroOutside rightChart leftChart ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant
  have sizeCap : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
  have localB : W+Int.ofNat (8*m)≤Bc-1 := by
    rw [layout]
    change W+((8*m:Nat):Int)≤W+(((n+2)*m:Nat):Int)-1
    omega
  have neq : (Fin.last k : Fin (k+1))≠lane.castSucc := by
    intro eq; have h:=congrArg Fin.val eq; have l:=lane.isLt; change k=lane.val at h; omega
  have zWall(v : Int):texEpochLaneGuideRead D hg (z.tapeB v) (Fin.last k)=texEpochLaneGuideRead D hg (c.tapeB v) (Fin.last k) :=
    zOtherGuide v _ neq
  have lowProtected (u v : Fin (TexActualSuccessShiftA p a)) (h:texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp v):slotLow u=slotLow v:=by
    exact lowRaw _ _ (texActualShiftPreparedRawProtectedMaterial hA hp u v h)
  have capNow (i : Nat) (hi : i≤6*m) :
      texEpochSlotOneWindowCap (z.tapeA (z.headA+Int.ofNat i))=decide (i=0∨i=6*m) := by
    rw [show z.headA=Aj+Int.ofNat m from mA]
    have addr : Aj+Int.ofNat m+Int.ofNat i=Aj+Int.ofNat (m+i) := by
      change Aj+(m:Int)+(i:Int)=Aj+((m+i:Nat):Int)
      omega
    rw [addr]
    exact mCap i hi
  obtain ⟨tMeasured,tMode,tA,tB,tData,tOtherB,tGuide,tControl,tOffB,tPrefix,tOtherA,tRawA,tBound⟩:=
    texOriginalActualSuccessfulShiftTail hp hd hh hr hg D E lane slotLow lowOld lowProtected hA z rfl Aj W m used mp fit mA mB
      capNow
      (fun i hi=>(lowRaw _ _ (zRawA _)).trans (lowChart i hi))
      (fun v lo hi=>(zWall v).trans (wallChart v lo hi))
      (fun v lo hi=>(zLeft v).trans (leftChart v lo hi))
      (fun i hi=>(zLeft _).trans (savedLeft i hi))
      ownsA ownsB writesA writesB (fun i hi=>wholeLease i (by have cap:=Nat.mul_le_mul_right m Kp; omega)) stageGrant
      (fun v lo hi=>bLease v lo (hi.trans localB)) wGrant
  let tSeed:=phaseSpliceView (0:Fin 23) (phaseSpliceNewCfg 12 mOut)
  let out:=run tail tSeed tPaid
  have seed23 : phaseSpliceOldCfg 14 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 z)))=tSeed:=rfl
  rw [seed23] at tMeasured tMode tA tB tData tOtherB tGuide tControl tOffB tPrefix tOtherA tRawA
  have joined:=texOriginalMeasuredWriteBankAppend a50 tail (phaseSpliceOldCfg 38 pSeed) (phaseSpliceNewCfg 12 mOut) (0:Fin 23) out
    (pPaid+mPaid) tPaid (by dsimp [tPaid]; omega) ownsA ownsB joinM tMeasured
  rw [show (phaseSpliceNewCfg 12 mOut).state=49 from congrArg (phaseSpliceNewMode 12) mMode] at joined
  have seed73 : phaseSpliceOldCfg 23 (phaseSpliceOldCfg 38 pSeed)=c := by
    cases c with
    | mk state ta tb pa pb =>
      change state=0 at entry
      subst state
      rfl
  rw [seed73] at joined
  have groupedTable : phaseSpliceTable a50 tail (49:Fin 50) (0:Fin 23)=
      texActualSuccessfulShiftLaneGroupedTableMaterial hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB :=
    texActualShiftLaneNamedBankGroupingMaterial hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB
  have originalTable : phaseSpliceTable a50 tail (49:Fin 50) (0:Fin 23)=T :=
    groupedTable.trans (texActualSuccessfulShiftLaneTableGroupingMaterial hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB).symm
  rw [originalTable] at joined
  have exactEnd:y=phaseSpliceNewCfg 50 out:=joined.atStop
  have joinedExact : TexOriginalMeasuredWriteBank T c paid y ownsA ownsB := by
    rw [exactEnd]
    exact joined
  have guideEq(v : Int) : stationarySlotPayload (texEpochRecordGuidePos hg) (out.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v) :=
    tGuide v
  have prefixEq(i : Nat)(hi:i<m) : out.tapeA (Aj+Int.ofNat i)=z.tapeA (Aj+Int.ofNat i) :=
    tPrefix i hi
  have dataEq(i : Nat)(hi:i≤6*m) :
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (out.tapeB (W+Int.ofNat i))) lane=
      if i≤span then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (z.tapeB (W+Int.ofNat (used+i)))) lane
      else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (z.tapeB (S+Int.ofNat (i-(span+1))))) lane).1,false) := tData i hi
  have tailOff(v : Int)(away:v<W∨W+Int.ofNat (6*m)<v) : out.tapeB v=z.tapeB v := tOffB v away
  have tailLeft(v : Int):texEpochRecordLeftRead hg (out.tapeB v)=texEpochRecordLeftRead hg (z.tapeB v) := by
    unfold texEpochRecordLeftRead
    rw [guideEq v]
  have tailGuide(v : Int)(j : Fin (k+1)):texEpochLaneGuideRead D hg (out.tapeB v) j=texEpochLaneGuideRead D hg (z.tapeB v) j := by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [guideEq v]
  refine ⟨joinedExact,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [exactEnd]; exact congrArg (phaseSpliceNewMode 50) tMode
  · rw [exactEnd]; exact tA
  · rw [exactEnd]; exact tB
  · intro i hi; rw [exactEnd]
    change texEpochIncomingSlotDatum hp E (out.tapeA (Aj+Int.ofNat i)) lane=_
    rw [prefixEq i (by omega)]
    exact zEmit i hi
  · intro i hi; rw [exactEnd]
    change (texEpochIncomingSlotDatum hp E (out.tapeA (Aj+Int.ofNat i)) lane).2=_
    rw [prefixEq i hi]
    exact zValid i hi
  · intro i hi; rw [exactEnd]
    change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (W+Int.ofNat i))) lane=_
    rw [dataEq i hi]
    split <;> rw [zRawB]
  · intro j hj v; rw [exactEnd]
    exact (tOtherA j hj v).trans (zOtherA j hj v)
  · intro j hj v; rw [exactEnd]; exact (tOtherB j hj v).trans (congrArg (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E w j) (zRawB v))
  · intro v; rw [exactEnd]; exact (tControl v).trans (congrArg (texEpochMirrorRawControl hp hd hh hr) (zRawB v))
  · intro v away; rw [exactEnd]
    change out.tapeB v=c.tapeB v
    rw [tailOff v away]
    exact zOffB v away
  · intro v; rw [exactEnd]; exact (tRawA v).trans (zRawA v)
  · intro v; rw [exactEnd]; exact (tailLeft v).trans (zLeft v)
  · intro v j hj; rw [exactEnd]
    exact (tailGuide v j).trans (zOtherGuide v j hj)
  · intro v lo hi; rw [exactEnd]; exact (tailGuide v lane.castSucc).trans (zCleared v lo hi)
  · dsimp [paid]
    rw [show (2*n+82)*m=(n+13)*m+(n+26)*m+43*m by rw [←Nat.add_mul,←Nat.add_mul]; congr 1; omega]
    omega

end TwoTapes.Physical.Preparation
