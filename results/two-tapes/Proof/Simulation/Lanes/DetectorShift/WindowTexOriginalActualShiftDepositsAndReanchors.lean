module
public import WindowTexOriginalActualShiftReturnsFromSavedToW
public import WindowTexActualEpochInitialWindowDepositSigned
public import WindowTexOriginalActualActiveStageRewindsAndConsumesNear
public import WindowTexActualSuccessShiftPrimitiveRows
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete physical successful-shift readback from the actually
filled active stage far cap. Skip/erase near marker, traverse only
bounded saved→W guides, deposit full glyph+mark into W in its real
increasing physical scan order, then reanchor A to the true current
slot low. Other logical lanes, original raw controls and the
shared saved marker are retained; no extra slot length scan. -/
theorem texOriginalActualShiftDepositsAndReanchors {p a b k g r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (lowFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj W : Int) (m : Nat) (mp : 0<m)
    (atFar : c.headA=Aj+Int.ofNat (7*m))
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (range : W+Int.ofNat (6*m)≤c.headB ∧ c.headB≤W+Int.ofNat (8*m))
    (wallChart : ∀ z,W+Int.ofNat (6*m)≤z→z≤c.headB→
      texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (ownsA ownsB writesA writesB : Int→Prop) (aLease : ∀ i≤7*m,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ z,W≤z→z≤c.headB→ ownsB z)
    (nearWrite : writesA (Aj+Int.ofNat m))
    (wLease : ∀ i≤6*m,ownsB (W+Int.ofNat i) ∧ writesB (W+Int.ofNat i)) :
    let stageCross := texOriginalActualStageLeaveFar (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageSeek := signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left .stay false
    let erase := texOriginalActualStageNearErase (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageReturn := phaseSpliceTable (phaseSpliceTable stageCross stageSeek (1:Fin 2) (0:Fin 2)) erase
      (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let wall := fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let windowReturn := phaseSpliceTable
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) wall)
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg))
      (1:Fin 2) (0:Fin 2)
    let prepare := phaseSpliceTable stageReturn windowReturn (phaseSpliceNewMode 4 (1:Fin 2)) (0:Fin 4)
    let deposit := texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
    let write := phaseSpliceTable prepare deposit (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 2)
    let home := signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
    let T := phaseSpliceTable write home (phaseSpliceNewMode 10 (1:Fin 2)) (0:Fin 2)
    let seed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))))
    let d := 1+6*m+1
    let e := (c.headB-(W+Int.ofNat (6*m))).toNat+1+(6*m+1)
    let paid := d+e+(6*m+1)+(7*m+1)
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 12 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 12 (1:Fin 2) ∧ y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=
      texEpochIncomingSlotDatum hp E (c.tapeA (Aj+Int.ofNat (m+i))) lane) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,z<W ∨ W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠Aj+Int.ofNat m→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ paid≤27*m+6 := by
  intro stageCross stageSeek erase stageReturn wall windowReturn prepare deposit write home T seed d e paid R y
  let base := Aj+Int.ofNat m
  have far : c.headA=base+Int.ofNat (6*m) := by
    rw [atFar]
    change Aj+((7*m:Nat):Int)=Aj+(m:Int)+((6*m:Nat):Int)
    omega
  have stageCap (i : Nat) (hi : i≤6*m) : texEpochSlotOneWindowCap (c.tapeA (base+Int.ofNat i))=decide (i=0∨i=6*m) := by
    dsimp [base]; rw [Int.add_assoc,←Int.natCast_add]; exact cap i hi
  have stageLease (i : Nat) (hi : i≤6*m) : ownsA (base+Int.ofNat i) := by
    dsimp [base]; rw [Int.add_assoc,←Int.natCast_add]; exact aLease _ (by omega)
  have parkB : ownsB c.headB := bLease _ (by
    have lb:=range.1
    change W+((6*m:Nat):Int)≤c.headB at lb
    omega) le_rfl
  obtain ⟨stageEarly,stageMode,stageA,stageB,stageRawB,capNow,stageRawA,stageOutside,stageVisits,_⟩ :=
    texOriginalActualActiveStageRewindsAndConsumesNear c entry base m mp far stageCap ownsA ownsB writesA parkB stageLease nearWrite
  let stageSeed := phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
  let stageStop := run stageReturn stageSeed d
  have measuredS : TexOriginalMeasuredWriteBank stageReturn stageSeed d stageStop ownsA ownsB :=
    ⟨by change ∀t<d,(run stageReturn stageSeed t).state≠(run stageReturn stageSeed d).state; rw [stageMode]; exact stageEarly,rfl,stageVisits⟩
  let x := phaseSpliceView (0:Fin 2) stageStop
  have xRawB : x.tapeB=c.tapeB := stageRawB
  have xB : x.headB=c.headB := stageB
  have xA : x.headA=base := stageA
  have route := texOriginalActualShiftReturnsFromSavedToW D hg x rfl W m (by rw [xB]; exact range)
    (by rw [xRawB,xB]; exact wallChart) (by rw [xRawB]; exact leftChart) ownsA ownsB
    (by
      rw [xA]
      have h:=stageLease 0 (Nat.zero_le _)
      rw [show base+Int.ofNat 0=base from Int.add_zero _] at h
      exact h) (by rw [xB]; exact bLease)
  obtain ⟨returnRun,returnCap⟩ := route
  rw [xB] at returnRun returnCap
  let wStop : Configuration 4 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),x.tapeA,x.tapeB,x.headA,W⟩
  have measuredW : TexOriginalMeasuredWriteBank windowReturn (phaseSpliceView (0:Fin 4) stageStop) e wStop ownsA ownsB :=
    ⟨returnRun.1,returnRun.2.1,returnRun.2.2⟩
  have joined := texOriginalMeasuredWriteBankAppend stageReturn windowReturn stageSeed stageStop (0:Fin 4) wStop
    d e (by dsimp [e]; omega) ownsA ownsB measuredS measuredW
  rw [stageMode] at joined
  let z := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 6 wStop)
  have zA : z.headA=base := xA
  have zRawB : z.tapeB=c.tapeB := xRawB
  have zB : z.headB=W := rfl
  have zCap (i : Nat) (hi : i≤6*m) : texEpochSlotOneWindowCap (z.tapeA (z.headA+Int.ofNat i))=decide (i=6*m) := by
    rw [zA]; exact capNow i hi
  let onlyW := fun v : Int=>W≤v ∧ v≤W+Int.ofNat (6*m)
  have depositLease (i : Nat) (hi : i≤6*m) :
      ownsB (texActualDetectorCaptureAddress false z.headB i) ∧ onlyW (texActualDetectorCaptureAddress false z.headB i) := by
    change ownsB (z.headB+Int.ofNat i) ∧ onlyW (z.headB+Int.ofNat i)
    rw [zB]
    refine ⟨(wLease i hi).1,?_,?_⟩
    · change W≤W+(i:Int)
      omega
    · change W+(i:Int)≤W+((6*m:Nat):Int)
      omega
  obtain ⟨depEarly,depMode,depA,depB,depRawA,depData,depVisits,depOuter,depControl,depOther,depOutside⟩ :=
    texEpochActualInitialWindowDepositSigned hp hd hh hr E lane hg false z m rfl zCap ownsA ownsB onlyW
      (fun i hi=>by rw [zA]; exact stageLease i hi) depositLease
  let depStop := run deposit z (6*m+1)
  have measuredD : TexOriginalMeasuredWriteBank deposit z (6*m+1) depStop ownsA ownsB :=
    ⟨by change ∀t<6*m+1,(run deposit z t).state≠(run deposit z (6*m+1)).state; rw [depMode]; intro t ht; rw [depEarly t ht]; decide,rfl,depVisits⟩
  have writeRun := texOriginalMeasuredWriteBankAppend prepare deposit (phaseSpliceOldCfg 4 stageSeed)
    (phaseSpliceNewCfg 6 wStop) (0:Fin 2) depStop (d+e) (6*m+1) (Nat.succ_pos _) ownsA ownsB joined measuredD
  let h := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 10 depStop)
  have hA : h.headA=Aj+Int.ofNat (7*m) := by
    change depStop.headA=_
    rw [depA,zA]
    change Aj+(m:Int)+((6*m:Nat):Int)=Aj+((7*m:Nat):Int)
    omega
  have hB : h.headB=W+Int.ofNat (6*m) := depB
  have hRawA (v : Int) : stationarySlotOld (by decide : 0<2) (h.tapeA v)=stationarySlotOld (by decide : 0<2) (c.tapeA v) := by
    change stationarySlotOld (by decide : 0<2) (depStop.tapeA v)=_
    rw [depRawA]; exact stageRawA v
  have addr (i : Nat) (hi : i<7*m+1) : signedRulerAddress h.headA .left i=Aj+Int.ofNat (7*m-i) := by
    rw [hA]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    change Aj+((7*m:Nat):Int)-(i:Int)=Aj+((7*m-i:Nat):Int)
    omega
  have seen (i : Nat) (hi : i<7*m+1) : slotLow (h.tapeA (signedRulerAddress h.headA .left i))=decide (i+1=7*m+1) := by
    rw [addr i hi]
    exact ((lowFactor _ _ (hRawA _)).trans (lowChart _ (Nat.sub_le _ _))).trans (decide_eq_decide.mpr (by omega))
  have homeRun := texOriginalActualStageASeek slotLow .left h rfl (7*m+1) (Nat.succ_pos _) seen ownsA ownsB
    (depVisits _ le_rfl).2 (fun i hi=>by rw [addr i hi]; exact aLease _ (Nat.sub_le _ _))
  have homePose : signedRulerAddress h.headA .left (7*m+1-1)=Aj := by
    rw [addr _ (by omega),show 7*m-(7*m+1-1)=0 by omega]
    exact Int.add_zero _
  rw [homePose,hB] at homeRun
  let out : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨1,h.tapeA,h.tapeB,Aj,W+Int.ofNat (6*m)⟩
  have measuredHome : TexOriginalMeasuredWriteBank home h (7*m+1) out ownsA ownsB :=
    ⟨homeRun.1,homeRun.2.1,homeRun.2.2⟩
  have complete := texOriginalMeasuredWriteBankAppend write home (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 stageSeed))
    (phaseSpliceNewCfg 10 depStop) (0:Fin 2) out (d+e+(6*m+1)) (7*m+1) (Nat.succ_pos _)
    ownsA ownsB writeRun measuredHome
  have actualDepMode : (phaseSpliceNewCfg 10 depStop).state=phaseSpliceNewMode 10 (1:Fin 2) :=
    congrArg (phaseSpliceNewMode 10) depMode
  rw [actualDepMode] at complete
  have endExact : y=phaseSpliceNewCfg 12 out := complete.atStop
  refine ⟨complete.first,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,complete.visits,?_⟩
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · intro i hi
    rw [endExact]
    have h := depData i hi
    rw [zB,zA] at h
    exact h.trans (by
      have sameAddr : base+Int.ofNat i=Aj+Int.ofNat (m+i) := by
        change Aj+(m:Int)+(i:Int)=Aj+((m+i:Nat):Int)
        omega
      rw [sameAddr]
      exact texOriginalActualStageDatumFromOldA hp E lane _ _ (stageRawA _))
  · intro j hj v
    rw [endExact]
    exact (depOther j hj (6*m+1) v).trans (by rw [zRawB])
  · intro v
    rw [endExact]
    exact (depOuter (6*m+1) v).trans (by rw [zRawB])
  · intro v
    rw [endExact]
    exact (depControl (6*m+1) v).trans (by rw [zRawB])
  · intro v away
    rw [endExact]
    exact (depOutside (6*m+1) le_rfl v (by intro h; exact away.elim (fun lo=>not_lt_of_ge h.1 lo) (fun hi=>not_lt_of_ge h.2 hi))).trans (congrFun zRawB v)
  · intro v
    rw [endExact]; exact hRawA v
  · intro v hv
    rw [endExact]
    change depStop.tapeA v=_
    rw [depRawA]
    exact stageOutside v hv
  · change e≤8*m+2 at returnCap
    change d+e+(6*m+1)+(7*m+1)≤27*m+6
    dsimp [d]
    omega

end TwoTapes.Physical.Preparation
