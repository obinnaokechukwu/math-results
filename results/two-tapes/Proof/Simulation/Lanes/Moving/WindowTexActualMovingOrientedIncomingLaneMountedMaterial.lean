module
public import WindowTexActualMovingOrientedIncomingBranchMaterial
public import WindowTexOriginalActualSignBranchMount
public import WindowTexActualMovingSignReadFromWHighMaterial
import WindowTexActualMountedTwinBranchEarlyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual physical sign read from W-high followed by the selected
signed incoming capture in one compile-time finite table. The
whole child lane is staged in increasing absolute coordinates and
the actual child-left cue remains in the parent local window. -/
theorem texActualMovingOrientedIncomingLaneMountedMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (reverse : Bool)
    (low high slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (slotFactor : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→slotLow x=slotLow y)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W center : Int) (m h : Nat) (mp : 0<m)
    (v : TexActualVirtualRecordMaterial k g) (within : 2*m≤h ∧ h≤4*m)
    (atWall : c.headB=W+Int.ofNat (6*m))
    (signBit : texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse)
    (headValue : texActualOrientedWindowColumnMaterial center m reverse h=v.head lane)
    (wChart : ∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (W+Int.ofNat i))) lane=
      (v.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=v.head lane)))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i); low w=decide (i=0) ∧ high w=decide (i+1=m))
    (slotChart : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (wallChart : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (ownsA ownsB writesA writesB : Int→Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (spanLease : ∀ z,W≤z→z≤W+Int.ofNat (8*m+1+lane.val)→ ownsB z)
    (grant : writesB (W+Int.ofNat (if reverse then h+2*m else h-2*m))) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .right .stay true false
    let inlet := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
      (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
      (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
    let read := phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
      (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
    let posId := phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
    let negId := phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
    let width := (((lane.val+2)+8)+2+12+4)
    let posTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane false low high slotLow
    let negTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane true low high slotLow
    let T := phaseSpliceTable (phaseSpliceTable read posTable posId (0:Fin width))
      negTable (phaseSpliceOldMode width negId) (0:Fin width)
    let seedRead := phaseSpliceOldCfg 3 (phaseSpliceOldCfg (lane.val+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let R := run T (phaseSpliceOldCfg width (phaseSpliceOldCfg width seedRead))
    let clock := m+m+(m+m)+(lane.val+1)+1
    let _S := W+Int.ofNat (8*m+1+lane.val)
    let j := lane.val
    let d := j+1+(m+m+(m+m))+(6*m-h+1)
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let far := texActualDetectorCaptureAddress reverse cue (4*m)
    let paid := d+(4*m+1+(4*m+1))+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1))
    let y := R (clock+paid)
    let localStop := phaseSpliceNewMode ((((lane.val+2)+8)+2)+12) (phaseSpliceNewMode 2 (1:Fin 2))
    let posStop := phaseSpliceOldMode width (phaseSpliceNewMode (8+(lane.val+2)+3) localStop)
    let negStop := phaseSpliceNewMode (8+(lane.val+2)+3+width) localStop
    (∀ t<clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop) ∧
    y.state=(if reverse then negStop else posStop) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=true ∧
    (∀ i≤4*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      (v.data lane (v.head lane+Int.ofNat i-Int.ofNat (2*m)),decide (i=2*m))) ∧
    (∀ z,z≠cue→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ i≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) i=texEpochIncomingSlotDatum hp E (c.tapeA z) i) ∧
    (∀ t≤clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair inlet read posId negId width posTable negTable T seedRead R clock S j d cue far paid y localStop posStop negStop
  have srA (i : Nat) (hi : i<m) : ownsA (c.headA+Int.ofNat i) := (leaseA i (by omega)).1
  have srB (i : Nat) (hi : i≤2*m+lane.val+1) : ownsB (c.headB+Int.ofNat i) := by
    apply spanLease
    · rw [atWall]
      change W≤W+((6*m:Nat):Int)+(i:Int)
      omega
    · rw [atWall]
      change W+((6*m:Nat):Int)+(i:Int)≤W+((8*m+1+lane.val:Nat):Int)
      omega
  have readResult := texActualMovingSignReadFromWHighMaterial D hg low high c entry W m lane.val mp atWall short
    ownsA ownsB srA srB
  obtain ⟨early,readExact,readVisits⟩ := readResult
  let readEnd := run read seedRead clock
  have hState : readEnd.state=if reverse then negId else posId := by
    change (run read seedRead clock).state=_
    rw [readExact]
    change phaseSpliceNewMode (8+(lane.val+2)) (if texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k) then (2:Fin 3) else 1)=_
    rw [show texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=reverse from signBit]
    cases reverse <;> rfl
  let x : Configuration 2 (TexActualSuccessShiftA p a) _ := ⟨0,c.tapeA,c.tapeB,c.headA,S⟩
  have hx : phaseSpliceView (0:Fin width) readEnd=
      (⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration width (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) := by
    have eta (z : Configuration width (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
        z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    rw [eta (phaseSpliceView (0:Fin width) readEnd)]
    change (⟨0,readEnd.tapeA,readEnd.tapeB,readEnd.headA,readEnd.headB⟩ : Configuration width _ _)=_
    change (⟨0,(run read seedRead clock).tapeA,(run read seedRead clock).tapeB,(run read seedRead clock).headA,(run read seedRead clock).headB⟩ : Configuration width _ _)=_
    rw [readExact]
  have branchRun := texActualMovingOrientedIncomingBranchMeasuredMaterial hp hd hh hr hg D E lane reverse low high slotLow
    slotFactor x rfl W center m h mp v within rfl headValue wChart short slotChart cap wallChart
    ownsA ownsB writesA writesB leaseA spanLease grant
  obtain ⟨branchEarly,branchState,headA',headB',cueTrue,data,off,other,left,raw,keptProtected,otherA,visits⟩ := branchRun
  let branchTable := texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane reverse low high slotLow
  let branchSeed : Configuration width (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have vChosen : ∀ t≤paid,ownsA (run branchTable branchSeed t).headA ∧ ownsB (run branchTable branchSeed t).headB := visits
  have eChosen : ∀ i<paid,(run branchTable branchSeed i).state≠localStop := branchEarly
  have selected (sign : Bool) (eq : reverse=sign) :
      branchTable=texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane sign low high slotLow :=
    congrArg (fun s=>texActualMovingOrientedIncomingBranchTableMaterial hp hd hh hr hg D E lane s low high slotLow) eq
  have diff : posId≠negId := by intro eq; have v := congrArg Fin.val eq; dsimp [posId,negId,phaseSpliceNewMode] at v; omega
  have positive : 0<paid := by dsimp [paid]; omega
  have pVisits : reverse=false→∀ t≤paid,
      ownsA (run posTable (phaseSpliceView (0:Fin width) readEnd) t).headA ∧
      ownsB (run posTable (phaseSpliceView (0:Fin width) readEnd) t).headB := by
    intro sign t ht
    have table : branchTable=posTable := selected false sign
    rw [hx,←table]
    exact vChosen t ht
  have nVisits : reverse=true→∀ t≤paid,
      ownsA (run negTable (phaseSpliceView (0:Fin width) readEnd) t).headA ∧
      ownsB (run negTable (phaseSpliceView (0:Fin width) readEnd) t).headB := by
    intro sign t ht
    have table : branchTable=negTable := selected true sign
    rw [hx,←table]
    exact vChosen t ht
  obtain ⟨lift,pre,allVisits⟩ := texOriginalActualSignBranchMount read posTable negTable posId negId diff
    (0:Fin width) (0:Fin width) seedRead clock readEnd rfl early reverse hState paid positive ownsA ownsB readVisits pVisits nVisits
  have pEarly : reverse=false→∀ i<paid,
      (run posTable (phaseSpliceView (0:Fin width) readEnd) i).state≠localStop := by
    intro sign i hi
    have table : branchTable=posTable := selected false sign
    rw [hx,←table]
    exact eChosen i hi
  have nEarly : reverse=true→∀ i<paid,
      (run negTable (phaseSpliceView (0:Fin width) readEnd) i).state≠localStop := by
    intro sign i hi
    have table : branchTable=negTable := selected true sign
    rw [hx,←table]
    exact eChosen i hi
  have noEarly : ∀ t<clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop :=
    texActualMountedTwinBranchEarlyMaterial R (run read seedRead)
      (run posTable (phaseSpliceView (0:Fin width) readEnd))
      (run negTable (phaseSpliceView (0:Fin width) readEnd))
      localStop reverse clock paid pre lift pEarly nEarly
  have endpoint : R (clock+paid)=if reverse then
      phaseSpliceNewCfg (8+(lane.val+2)+3+width) (run negTable (phaseSpliceView (0:Fin width) readEnd) paid)
      else phaseSpliceOldCfg width (phaseSpliceNewCfg (8+(lane.val+2)+3) (run posTable (phaseSpliceView (0:Fin width) readEnd) paid)) :=
    lift paid le_rfl positive
  rw [hx] at endpoint
  refine ⟨noEarly,?_⟩
  cases reverse with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at endpoint
    rw [show y=R (clock+paid) from rfl,endpoint]
    exact ⟨congrArg (fun q=>phaseSpliceOldMode width (phaseSpliceNewMode (8+(lane.val+2)+3) q)) branchState,headA',headB',cueTrue,data,off,other,left,raw,keptProtected,otherA,allVisits⟩
  | true =>
    rw [ite_eq_left rfl] at endpoint
    rw [show y=R (clock+paid) from rfl,endpoint]
    exact ⟨congrArg (phaseSpliceNewMode (8+(lane.val+2)+3+width)) branchState,headA',headB',cueTrue,data,off,other,left,raw,keptProtected,otherA,allVisits⟩

end TwoTapes.Physical.Preparation
