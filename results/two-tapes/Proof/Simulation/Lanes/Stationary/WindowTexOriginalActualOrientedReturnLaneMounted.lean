module
public import WindowTexOriginalActualOrientedReturnBranchMeasured
public import WindowTexOriginalActualSignBranchMount
public import WindowTexActualMovingSignReadFromWHighMaterial
import WindowTexActualMountedTwinBranchEarlyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual W-high  →  read the physically stored lane sign  →  the
literal positive or negative return writer. Both branches are
in one finite table. The supplied logical sign must equal the
actual reserved word; no new bit or state-dependent controller. -/
theorem texOriginalActualOrientedReturnLaneMounted {p a b k g r : Nat}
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
    (atWall : c.headB=W+Int.ofNat (6*m))
    (signBit : texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat (8*m+1+lane.val))) (Fin.last k)=reverse)
    (low high : Fin (TexActualSuccessShiftA p a) → Bool)
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=m))
    (cueChart : ∀ z,W+Int.ofNat (if reverse then h+2*m else h-2*m)≤z → z≤W+Int.ofNat (8*m+1+lane.val) →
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
    (spanLease : ∀ z,W≤z → z≤W+Int.ofNat (8*m+1+lane.val) → ownsB z)
    (grant : writesGuide (W+Int.ofNat (if reverse then h+2*m else h-2*m)))
    (writeGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) low high .right .stay true false
    let inlet := phaseSpliceTable (phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4))
      (texOriginalSignReserveFixedWalk (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) lane.val)
      (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (lane.val+2))
    let read := phaseSpliceTable inlet (texOriginalActualSignReadRows (a:=TexActualSuccessShiftA p a) D hg)
      (phaseSpliceNewMode 8 (Fin.last (lane.val+1))) (0:Fin 3)
    let posId := phaseSpliceNewMode (8+(lane.val+2)) (1:Fin 3)
    let negId := phaseSpliceNewMode (8+(lane.val+2)) (2:Fin 3)
    let posTable := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane false slotLow
    let negTable := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane true slotLow
    let T := phaseSpliceTable (phaseSpliceTable read posTable posId (0:Fin 10))
      negTable (phaseSpliceOldMode 10 negId) (0:Fin 10)
    let seedRead := phaseSpliceOldCfg 3 (phaseSpliceOldCfg (lane.val+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let R := run T (phaseSpliceOldCfg 10 (phaseSpliceOldCfg 10 seedRead))
    let clock := m+m+(m+m)+(lane.val+1)+1
    let S := W+Int.ofNat (8*m+1+lane.val)
    let cue := W+Int.ofNat (if reverse then h+2*m else h-2*m)
    let d := (S-cue).toNat+1
    let far := texActualDetectorCaptureAddress reverse cue (4*m)
    let paid := d+1+(4*m+1)+(4*m+1+((W+Int.ofNat (6*m)-far).toNat+1))
    let y := R (clock+paid)
    let localStop := phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))
    let posStop := phaseSpliceOldMode 10 (phaseSpliceNewMode (8+(lane.val+2)+3) localStop)
    let negStop := phaseSpliceNewMode (8+(lane.val+2)+3+10) localStop
    let word := fun w j=>texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
    (∀ t<clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop) ∧
    y.state=(if reverse then negStop else posStop) ∧
    y.headA=c.headA ∧ y.headB=W+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,word (y.tapeB (W+Int.ofNat i)) lane=
      (out.data lane (texActualOrientedWindowColumnMaterial center m reverse i),decide (texActualOrientedWindowColumnMaterial center m reverse i=out.head lane))) ∧
    texEpochLaneGuideRead D hg (y.tapeB cue) lane.castSucc=false ∧
    (∀ z,z≠cue  →  texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc) ∧
    (∀ z,∀ j,j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ j≠lane,∀ z,word (y.tapeB z) j=word (c.tapeB z) j) ∧
    (∀ z,(∀ i≤4*m,z≠texActualDetectorCaptureAddress reverse cue i) → y.tapeB z=c.tapeB z) ∧
    (∀ t≤clock+paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair inlet read posId negId posTable negTable T seedRead R clock S cue d far paid y localStop posStop negStop word
  have srA (i : Nat) (hi : i<m) : ownsA (c.headA+Int.ofNat i) := leaseA i (by omega)
  have srB (i : Nat) (hi : i≤2*m+lane.val+1) : ownsB (c.headB+Int.ofNat i) := by
    apply spanLease
    · rw [atWall]
      change W≤W+((6*m:Nat):Int)+(i:Int)
      omega
    · rw [atWall]
      change W+((6*m:Nat):Int)+(i:Int)≤W+((8*m+1+lane.val:Nat):Int)
      omega
  obtain ⟨early,readExact,readVisits⟩ := texActualMovingSignReadFromWHighMaterial D hg low high c entry W m lane.val mp atWall short
    ownsA ownsB srA srB
  let readEnd := run read seedRead clock
  have hState : readEnd.state=if reverse then negId else posId := by
    change (run read seedRead clock).state=_
    rw [readExact]
    change phaseSpliceNewMode (8+(lane.val+2)) (if texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k) then (2:Fin 3) else 1)=_
    rw [show texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)=reverse from signBit]
    cases reverse <;> rfl
  let x : Configuration 2 (TexActualSuccessShiftA p a) _ := ⟨0,c.tapeA,c.tapeB,c.headA,S⟩
  have hx : phaseSpliceView (0:Fin 10) readEnd=
      (⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) := by
    have eta (z : Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
        z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
    rw [eta (phaseSpliceView (0:Fin 10) readEnd)]
    change (⟨0,readEnd.tapeA,readEnd.tapeB,readEnd.headA,readEnd.headB⟩ : Configuration 10 _ _)=_
    change (⟨0,(run read seedRead clock).tapeA,(run read seedRead clock).tapeB,(run read seedRead clock).headA,(run read seedRead clock).headB⟩ : Configuration 10 _ _)=_
    rw [readExact]
  obtain ⟨branchEarly,branchState,headA',headB',tapeA',data,erased,ownOther,other,left,lanes,off,visits⟩ :=
    texOriginalActualOrientedReturnBranchMeasured hp hd hh hr hg D E lane reverse slotLow x rfl
      W center m h mp v out source start rows actual within headValue rfl cueChart oldW wallChart stage cap slotChart
      ownsA ownsB writesGuide writesB leaseA spanLease grant writeGrant
  let branchTable := texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane reverse slotLow
  let branchSeed : Configuration 10 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
    ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  have vChosen : ∀ t≤paid,ownsA (run branchTable branchSeed t).headA ∧ ownsB (run branchTable branchSeed t).headB := visits
  have eChosen : ∀ i<paid,(run branchTable branchSeed i).state≠localStop := branchEarly
  have selected (sign : Bool) (eq : reverse=sign) :
      branchTable=texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane sign slotLow :=
    congrArg (fun s=>texOriginalActualOrientedReturnBranchTable hp hd hh hr hg D E lane s slotLow) eq
  have diff : posId≠negId := by intro eq; have w := congrArg Fin.val eq; dsimp [posId,negId,phaseSpliceNewMode] at w; omega
  have positive : 0<paid := by dsimp [paid]; omega
  have pVisits : reverse=false→∀ t≤paid,
      ownsA (run posTable (phaseSpliceView (0:Fin 10) readEnd) t).headA ∧
      ownsB (run posTable (phaseSpliceView (0:Fin 10) readEnd) t).headB := by
    intro sign t ht
    have table : branchTable=posTable := selected false sign
    rw [hx,←table]
    exact vChosen t ht
  have nVisits : reverse=true→∀ t≤paid,
      ownsA (run negTable (phaseSpliceView (0:Fin 10) readEnd) t).headA ∧
      ownsB (run negTable (phaseSpliceView (0:Fin 10) readEnd) t).headB := by
    intro sign t ht
    have table : branchTable=negTable := selected true sign
    rw [hx,←table]
    exact vChosen t ht
  obtain ⟨lift,pre,allVisits⟩ := texOriginalActualSignBranchMount read posTable negTable posId negId diff
    (0:Fin 10) (0:Fin 10) seedRead clock readEnd rfl early reverse hState paid positive ownsA ownsB readVisits pVisits nVisits
  have pEarly : reverse=false→∀ i<paid,
      (run posTable (phaseSpliceView (0:Fin 10) readEnd) i).state≠localStop := by
    intro sign i hi
    have table : branchTable=posTable := selected false sign
    rw [hx,←table]
    exact eChosen i hi
  have nEarly : reverse=true→∀ i<paid,
      (run negTable (phaseSpliceView (0:Fin 10) readEnd) i).state≠localStop := by
    intro sign i hi
    have table : branchTable=negTable := selected true sign
    rw [hx,←table]
    exact eChosen i hi
  have noEarly : ∀ t<clock+paid,(R t).state≠posStop ∧ (R t).state≠negStop :=
    texActualMountedTwinBranchEarlyMaterial R (run read seedRead)
      (run posTable (phaseSpliceView (0:Fin 10) readEnd))
      (run negTable (phaseSpliceView (0:Fin 10) readEnd))
      localStop reverse clock paid pre lift pEarly nEarly
  have endpoint : R (clock+paid)=if reverse then
      phaseSpliceNewCfg (8+(lane.val+2)+3+10) (run negTable (phaseSpliceView (0:Fin 10) readEnd) paid)
      else phaseSpliceOldCfg 10 (phaseSpliceNewCfg (8+(lane.val+2)+3) (run posTable (phaseSpliceView (0:Fin 10) readEnd) paid)) :=
    lift paid le_rfl positive
  rw [hx] at endpoint
  refine ⟨noEarly,?_⟩
  cases reverse with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at endpoint
    rw [show y=R (clock+paid) from rfl,endpoint]
    exact ⟨congrArg (fun q=>phaseSpliceOldMode 10 (phaseSpliceNewMode (8+(lane.val+2)+3) q)) branchState,headA',headB',tapeA',data,erased,ownOther,other,left,lanes,off,allVisits⟩
  | true =>
    rw [ite_eq_left rfl] at endpoint
    rw [show y=R (clock+paid) from rfl,endpoint]
    exact ⟨congrArg (phaseSpliceNewMode (8+(lane.val+2)+3+10)) branchState,headA',headB',tapeA',data,erased,ownOther,other,left,lanes,off,allVisits⟩

end TwoTapes.Physical.Preparation
