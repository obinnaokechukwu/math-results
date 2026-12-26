module
public import WindowTexOriginalActualOrientedChildReturnedDeposit
public import WindowTexActualMovingLaneReanchorsMaterial
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexOriginalActualShiftRetainedCuePaid
public import WindowTexOriginalActualRetainedEdgeConsumes
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The concrete sign-specific returned lane bank. From actual
selected reserve sign cell seek the real retained child-left cue,
erase it, deposit actual increasing child record in the literal
signed local direction, then actual A-low/W-high return. Ten
modes, installed once for each received sign branch. -/
def texOriginalActualOrientedReturnBranchTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool) :
    Table 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  let seek := taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false)
    (fun w=>texEpochLaneGuideRead D hg w lane.castSucc)
  let erase := texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) D hg lane false
  let find := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
  let deposit := texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
  let write := phaseSpliceTable find deposit (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
  let home := phaseSpliceTable (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false)
    (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) true) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable write home (phaseSpliceNewMode 4 (1:Fin 2)) (0:Fin 4)

/-- Actual returned selected lane on true sign-read branch.
The physical increasing child record already on A is the source;
its logical interpretation comes from the strict actual child I4
and actual counted trace, not from a guessed final W. This
measured branch restores the entire selected current W chart,
including actual exit head mark, and retires only its own cue. -/
theorem texOriginalActualOrientedReturnBranchMeasured {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat) (mp : 0<m)
    (v out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (start : Nat)
    (rows : List (Fin k  →  Fin g)) (actual : texActualVirtualRun source m start v=some (out,rows))
    (within : 2*m≤h ∧ h≤4*m)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (atSign : c.headB=W+Int.ofNat (8*m+1+lane.val))
    (cueChart : ∀ z,W+Int.ofNat (if reverse then h+2*m else h-2*m)≤z → z≤c.headB →
      texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=W+Int.ofNat (if reverse then h+2*m else h-2*m)))
    (oldW : ∀ i≤6*m,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (stage : ∀ i≤4*m,texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane=
      (out.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=out.head lane)))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (slotChart : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesGuide writesB : Int  →  Prop) (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (spanLease : ∀ z,W≤z → z≤c.headB → ownsB z)
    (grant : writesGuide (W+Int.ofNat (if reverse then h+2*m else h-2*m)))
    (writeGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane reverse slotLow
    let seed := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let R := run T seed
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let d := (c.headB-cue).toNat+1
    let far := texActualDetectorCaptureAddress reverse cue (4*m)
    let paid := d+1+(4*m+1)+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1))
    let y := R paid
    let word := fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) ∧
    y.state=phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2)) ∧ y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,word (y.tapeB (W+Int.ofNat i)) lane=
      (out.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=out.head lane))) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=false ∧
    (∀ z,z≠cue → texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,(∀ i≤4*m,z≠texActualDetectorCaptureAddress reverse cue i) → y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T seed R cue d far paid y word
  let mark := fun w:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)=>texEpochLaneGuideRead D hg w lane.castSucc
  let seek := taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) mark
  let erase := texOriginalActualShiftRetainedCueRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) D hg lane false
  let find := phaseSpliceTable seek erase (1:Fin 2) (0:Fin 2)
  let deposit := texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
  let write := phaseSpliceTable find deposit (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
  let home := phaseSpliceTable (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false)
    (texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) true) (1:Fin 2) (0:Fin 2)
  have idx : (if reverse then h+2*m else h-2*m)≤6*m := by cases reverse <;> simp <;> omega
  have cueLo : W≤cue := by dsimp [cue]; have nn : 0≤Int.ofNat (if reverse then h+2*m else h-2*m) := Int.natCast_nonneg _; omega
  have cueHi : cue≤c.headB := by
    rw [atSign]
    dsimp [cue]
    have h := Int.ofNat_le.mpr idx
    have lim : 6*m≤8*m+1+lane.val := by omega
    have both := Int.ofNat_le.mpr lim
    omega
  have wLease (i : Nat) (hi : i≤6*m) : ownsB (W+Int.ofNat i) ∧ writesB (W+Int.ofNat i) := by
    have lo : W≤W+Int.ofNat i := by
      have nn : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
      simpa only [Int.add_zero] using Int.add_le_add_left nn W
    have upper : W+Int.ofNat i≤c.headB := by
      rw [atSign]
      have h : i≤8*m+1+lane.val := by omega
      exact Int.add_le_add_left (Int.ofNat_le.mpr h) W
    exact ⟨spanLease _ lo upper,writeGrant i hi⟩
  have park : ownsA c.headA := by simpa using leaseA 0 (Nat.zero_le _)
  have path := texOriginalActualRetainedParkedBReverse mark c entry cue cueHi cueChart ownsA ownsB park
    (fun z lo hi=>spanLease z (by omega) hi)
  let seekStop : Configuration 2 (TexActualSuccessShiftA p a) _ := ⟨1,c.tapeA,c.tapeB,c.headA,cue⟩
  have seekMeasured : TexOriginalMeasuredWriteBank seek c d seekStop ownsA ownsB :=
    ⟨path.1,path.2.1,path.2.2⟩
  let x := phaseSpliceView (0:Fin 2) seekStop
  obtain ⟨eraseMode,eraseA,eraseB,eraseTape,eraseBit,eraseOutside,eraseOther,eraseLeft,eraseRaw,eraseVisits,_⟩ :=
    texOriginalActualShiftRetainedCuePaid D hg lane false x rfl ownsA ownsB writesGuide park (spanLease cue cueLo cueHi) grant
  let eraseStop := run erase x 1
  have eraseMeasured : TexOriginalMeasuredWriteBank erase x 1 eraseStop ownsA ownsB := by
    refine ⟨?_,rfl,eraseVisits⟩
    rw [show eraseStop.state=1 from eraseMode]
    intro t ht; have eq : t=0 := by omega
    subst t
    change (0:Fin 2)≠1
    decide
  have findRun := texOriginalMeasuredWriteBankAppend seek erase c seekStop (0:Fin 2) eraseStop d 1 (by decide)
    ownsA ownsB seekMeasured eraseMeasured
  let z := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 2 eraseStop)
  have zA : z.headA=c.headA := eraseA
  have zB : z.headB=cue := eraseB
  have zTape : z.tapeA=c.tapeA := eraseTape
  have zStage (i : Nat) (hi : i≤4*m) : texEpochIncomingSlotDatum hp E (z.tapeA (z.headA+Int.ofNat i)) lane=
      (out.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (v.head lane+Int.ofNat i-Int.ofNat (2*m)=out.head lane)) := by rw [zTape,zA]; exact stage i hi
  have zCap (i : Nat) (hi : i≤4*m) : texEpochSlotOneWindowCap (z.tapeA (z.headA+Int.ofNat i))=decide (i=4*m) := by rw [zTape,zA]; exact cap i hi
  obtain ⟨depEarly,depMode,depA,depB,depTape,depData,depOutside,depOther,depOuter,depVisits,_depGrant⟩ :=
    texOriginalActualOrientedChildReturnedDeposit hp hd hh hr hg E lane reverse z rfl W center m h v out within headValue zB
      zStage zCap ownsA ownsB writesB (fun i hi=>by rw [zA]; exact leaseA i hi) wLease
  let depStop := run deposit z (4*m+1)
  have depMeasured : TexOriginalMeasuredWriteBank deposit z (4*m+1) depStop ownsA ownsB := by
    refine ⟨?_,rfl,depVisits⟩
    rw [show depStop.state=1 from depMode]
    intro t ht; rw [depEarly t ht]; decide
  have writeRun := texOriginalMeasuredWriteBankAppend find deposit (phaseSpliceOldCfg 2 c) (phaseSpliceNewCfg 2 eraseStop)
    (0:Fin 2) depStop (d+1) (4*m+1) (Nat.succ_pos _) ownsA ownsB findRun depMeasured
  have eraseState : (phaseSpliceNewCfg 2 eraseStop).state=phaseSpliceNewMode 2 (1:Fin 2) := congrArg (phaseSpliceNewMode 2) eraseMode
  rw [eraseState] at writeRun
  have zOld (i : Nat) (hi : i≤6*m) : word (z.tapeB (W+Int.ofNat i)) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)) :=
    (congrArg (fun w=>texSharedWindowLaneWord hp hd hh hr E w lane) (eraseRaw _)).trans (oldW i hi)
  have restored := texOriginalActualOrientedWChartRestored W center m h lane reverse v out source start rows actual within headValue
    word z depStop zOld (fun i hi=>by simpa only [zB] using depData i hi)
    (fun z0 away=>depOutside z0 (by simpa only [zB] using away))
  let x2 := phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 4 depStop)
  have xA : x2.headA=c.headA+Int.ofNat (4*m) := depA.trans (congrArg (fun z=>z+Int.ofNat (4*m)) zA)
  have xB : x2.headB=far := by rw [show x2.headB=depStop.headB from rfl,depB,zB]
  have xTape : x2.tapeA=c.tapeA := depTape.trans zTape
  have xRange : W≤x2.headB ∧ x2.headB≤W+Int.ofNat (6*m) := by
    rw [xB]
    have coords:=texActualMovingOrientedChildCoordinatesFromMarkMaterial W center (v.head lane) m h reverse within headValue
    obtain ⟨j,hj,pose,_⟩:=coords (4*m) le_rfl
    change far=W+Int.ofNat j at pose
    rw [pose]
    have nn : (0:Int)≤Int.ofNat j := Int.ofNat_le.mpr (Nat.zero_le j)
    refine ⟨?_,Int.add_le_add_left (Int.ofNat_le.mpr hj) W⟩
    simpa only [Int.add_zero] using Int.add_le_add_left nn W
  have laneHeld (v : Int) (i : Fin (k+1)) (hi : i≠lane.castSucc) :
      texEpochLaneGuideRead D hg (x2.tapeB v) i=texEpochLaneGuideRead D hg (c.tapeB v) i := by
    have e := depOuter v
    change stationarySlotPayload (texEpochRecordGuidePos hg) (x2.tapeB v)=stationarySlotPayload (texEpochRecordGuidePos hg) (z.tapeB v) at e
    exact (congrArg (fun w=>D.symm (stationarySlotOld (by decide : 0<2) w) i) e).trans (eraseOther v i hi)
  have wallNow (v : Int) (lo : x2.headB≤v) (hi : v≤W+Int.ofNat (6*m)) :
      texEpochLaneGuideRead D hg (x2.tapeB v) (Fin.last k)=decide (v=W+Int.ofNat (6*m)) := by
    have diff : (Fin.last k : Fin (k+1))≠lane.castSucc := by
      intro eq; have h:=congrArg Fin.val eq; have b:=lane.isLt; change k=lane.val at h; omega
    rw [laneHeld _ _ diff]
    have low := xRange.1
    let i := (v-W).toNat
    have eq : Int.ofNat i=v-W := Int.toNat_of_nonneg (by omega)
    have ib : i≤6*m := by
      apply Int.ofNat_le.mp
      change Int.ofNat i ≤ Int.ofNat (6*m)
      rw [eq]
      omega
    have pose : v=W+Int.ofNat i := by omega
    rw [pose,wallChart i ib]
    apply decide_eq_decide.mpr
    constructor
    · intro same
      rw [same]
    · intro same
      exact Int.ofNat_inj.mp (Int.add_left_cancel same)
  have aNow (i : Nat) (hi : i≤4*m) : slotLow (x2.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by rw [xTape]; exact slotChart i hi
  obtain ⟨homeRun,_⟩ := texActualMovingLaneReanchorsMaterial slotLow (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    x2 rfl c.headA W m mp xA xRange aNow wallNow ownsA ownsB leaseA (fun z0 lo hi=>spanLease z0 lo (by
      rw [atSign]
      have bound : 6*m≤8*m+1+lane.val := by omega
      exact hi.trans (Int.add_le_add_left (Int.ofNat_le.mpr bound) W)))
  let homePaid := 4*m+1+((W+Int.ofNat (6*m)-far).toNat+1)
  rw [xB] at homeRun
  have homeEq : home=phaseSpliceTable
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false)
      (texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))) (1:Fin 2) (0:Fin 2) := by
    have rowEq : texOriginalActualRetainedEdgeRewindTable (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
        (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) true=
      texActualMovingWHighRightRows (a:=TexActualSuccessShiftA p a) (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)) := by
      funext mode aa bb
      rfl
    unfold home
    rw [rowEq]
  rw [←homeEq] at homeRun
  let finish : Configuration 4 (TexActualSuccessShiftA p a) _ :=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),depStop.tapeA,depStop.tapeB,c.headA,W+Int.ofNat (6*m)⟩
  have homeMeasured : TexOriginalMeasuredWriteBank home (phaseSpliceView (0:Fin 4) (phaseSpliceNewCfg 4 depStop))
    homePaid finish ownsA ownsB := ⟨homeRun.1,homeRun.2.1,homeRun.2.2⟩
  have full := texOriginalMeasuredWriteBankAppend write home (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    (phaseSpliceNewCfg 4 depStop) (0:Fin 4) finish (d+1+(4*m+1)) homePaid (by dsimp [homePaid]; omega)
    ownsA ownsB writeRun homeMeasured
  have depState : (phaseSpliceNewCfg 4 depStop).state=phaseSpliceNewMode 4 (1:Fin 2) := congrArg (phaseSpliceNewMode 4) depMode
  rw [depState] at full
  have endExact : y=phaseSpliceNewCfg 6 finish := full.atStop
  refine ⟨full.first,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,full.visits⟩
  · rw [endExact]; rfl
  · rw [endExact]; rfl
  · rw [endExact]; rfl
  · rw [endExact]; exact xTape
  · intro i hi; rw [endExact]; exact restored i hi
  · rw [endExact]
    exact (congrArg (fun w=>D.symm (stationarySlotOld (by decide : 0<2) w) lane.castSucc) (depOuter cue)).trans eraseBit
  · intro z0 away; rw [endExact]
    exact (congrArg (fun w=>D.symm (stationarySlotOld (by decide : 0<2) w) lane.castSucc) (depOuter z0)).trans
      (congrArg (fun w=>texEpochLaneGuideRead D hg w lane.castSucc) (eraseOutside z0 away))
  · intro z0 j hj; rw [endExact]; exact laneHeld z0 j hj
  · intro z0
    rw [endExact]
    exact (congrArg (fun w=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))) (depOuter z0)).trans (eraseLeft z0)
  · intro j hj z0
    rw [endExact]
    exact (depOther j hj z0).trans (congrArg (fun w=>texSharedWindowLaneWord hp hd hh hr E w j) (eraseRaw z0))
  · intro z0 away
    rw [endExact]
    have raw := depOutside z0 (by simpa only [zB] using away)
    have ne : z0≠cue := by
      intro eq
      apply away 0 (Nat.zero_le _)
      rw [eq]
      cases reverse <;> simp [texActualDetectorCaptureAddress]
    exact raw.trans (eraseOutside z0 ne)

end TwoTapes.Physical.Preparation
