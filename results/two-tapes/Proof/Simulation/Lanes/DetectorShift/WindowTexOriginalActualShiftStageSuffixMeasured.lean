module
public import WindowTexOriginalActualShiftStageSuffixBranches
public import WindowTexActualMovingSlotCapFactorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual chosen nine-mode retained/saved suffix bank, measured
from the true current retained W column and separately authored
active stage. Both empty/nonempty branches in one fixed table.
The full stage chart comes from actual glyph/mark capture and
actual fresh saved glyph/false-mark append, not a final chart
premise. -/
theorem texOriginalActualShiftStageSuffixMeasured {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (wall : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (W : Int) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (atRetained : c.headB=W+Int.ofNat used)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=0∨i=6*m))
    (wallChart : ∀ i≤6*m-used,wall (c.tapeB (c.headB+Int.ofNat i))=decide (i=6*m-used))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA : Int→Prop) (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤8*m,ownsB (W+Int.ofNat i)) :
    let T := texOriginalActualShiftStageSuffixTable hp hd hh hr hg E lane wall
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let span := 6*m-used
    let paid := (span+1)+(m+2)+used
    let y := R paid
    let S := W+Int.ofNat (7*m+1)
    let word := fun w=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) lane
    (∀ t<paid,(R t).state≠(if used=0 then (4:Fin 9) else 8)) ∧
    y.state=(if used=0 then (4:Fin 9) else 8) ∧ y.headA=c.headA+Int.ofNat (6*m) ∧
    y.headB=S+Int.ofNat (used-1) ∧ y.tapeB=c.tapeB ∧
    (∀ i≤6*m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      if i≤span then word (c.tapeB (c.headB+Int.ofNat i))
      else ((word (c.tapeB (S+Int.ofNat (i-(span+1))))).1,false)) ∧
    (∀ i≤6*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=decide (i=0∨i=6*m)) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,¬writesA z→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<paid,(R t).state≠(4:Fin 9) ∧ (R t).state≠(8:Fin 9)) := by
  intro T R span paid y S word
  have castAdd (u v : Nat) : Int.ofNat (u+v)=Int.ofNat u+Int.ofNat v := rfl
  let retain := texActualSuccessShiftRetainBranchRows (a:=a) hp hd hh hr hg E lane wall
  let seek := texOriginalActualSavedLeftSeekRows (a:=TexActualSuccessShiftA p a) (b:=TexOriginalSharedFrameB p b) hg
  let append := texOriginalShiftAppendSavedTable (a:=a) hp hd hh hr E lane hg false (texEpochSlotOneWindowCap (p:=p) (a:=a))
  let rStop := run retain c (span+1)
  have retainLease (i : Nat) (hi : i≤span) : ownsB (c.headB+Int.ofNat i) := by
    rw [atRetained,Int.add_assoc,←castAdd]
    exact leaseB _ (by dsimp [span] at hi; omega)
  obtain ⟨early,mode,rA,rB,rawB,data,visits,keptProtected,other,outside⟩ :=
    texActualSuccessShiftRetainBranchMeasured hp hd hh hr hg E lane wall c entry m used mp fit cap wallChart ownsA ownsB writesA leaseA retainLease
  have wallPose : rStop.headB=W+Int.ofNat (6*m) := by
    rw [rB,atRetained,Int.add_assoc,←castAdd,show used+span=6*m by dsimp [span]; omega]
  let x := phaseSpliceView (0:Fin 2) rStop
  have xB : x.headB=W+Int.ofNat (6*m) := wallPose
  have xA : x.headA=c.headA+Int.ofNat (span+(if used=0 then 0 else 1)) := rA
  have xRaw : x.tapeB=c.tapeB := rawB
  have marker (i : Nat) (hi : i≤m+1) :
      texEpochRecordLeftRead hg (x.tapeB (x.headB+Int.ofNat i))=decide (i=m+1) := by
    rw [xRaw,xB]; exact savedLeft i hi
  have seekLease (i : Nat) (hi : i≤m+1) : ownsB (x.headB+Int.ofNat i) := by
    rw [xB,Int.add_assoc,←castAdd]
    exact leaseB _ (by omega)
  have seekRun := texOriginalActualSavedLeftSeekOnly hg x rfl W m xB marker ownsA ownsB (visits _ le_rfl).1 seekLease
  let sStop := run seek x (m+2)
  have sEq : sStop=⟨1,rStop.tapeA,c.tapeB,x.headA,S⟩ := by
    have reached : sStop=⟨1,x.tapeA,x.tapeB,x.headA,S⟩ := seekRun.2.1
    rw [reached,xRaw]
    rfl
  let z := phaseSpliceView (0:Fin 2) sStop
  have zTape : z.tapeA=rStop.tapeA := by rw [show z.tapeA=sStop.tapeA from rfl,sEq]
  have zRaw : z.tapeB=c.tapeB := by rw [show z.tapeB=sStop.tapeB from rfl,sEq]
  have zA : z.headA=c.headA+Int.ofNat (span+(if used=0 then 0 else 1)) := by rw [show z.headA=sStop.headA from rfl,sEq]; exact xA
  have zB : z.headB=S := by rw [show z.headB=sStop.headB from rfl,sEq]
  let aStop := run append z used
  let writeAppend := fun v=>∃ i<used,v=z.headA+Int.ofNat i
  have appendCert (positive : 0<used) :
      (∀ t<used,(run append z t).state=0) ∧ aStop.state=1 ∧
      aStop.headA=c.headA+Int.ofNat (6*m) ∧ aStop.headB=S+Int.ofNat (used-1) ∧ aStop.tapeB=c.tapeB ∧
      (∀ i<used,texEpochIncomingSlotDatum hp E (aStop.tapeA (c.headA+Int.ofNat (span+1+i))) lane=
        ((word (c.tapeB (S+Int.ofNat i))).1,false)) ∧
      (∀ t≤used,ownsA (run append z t).headA ∧ ownsB (run append z t).headB) ∧
      (∀ v,texEpochIncomingSlotProtected hp (aStop.tapeA v)=texEpochIncomingSlotProtected hp (rStop.tapeA v)) ∧
      (∀ j≠lane,∀ v,texEpochIncomingSlotDatum hp E (aStop.tapeA v) j=texEpochIncomingSlotDatum hp E (rStop.tapeA v) j) ∧
      (∀ v,¬writeAppend v→aStop.tapeA v=rStop.tapeA v) := by
    have az : z.headA=c.headA+Int.ofNat (span+1) := by rw [zA,ite_eq_right (Nat.ne_of_gt positive)]
    have aCap (i : Nat) (hi : i≤used-1) : texEpochSlotOneWindowCap (z.tapeA (z.headA+Int.ofNat i))=decide (i=used-1) := by
      rw [zTape,az,Int.add_assoc,←castAdd]
      have bound : span+1+i≤6*m := by dsimp [span]; omega
      have h := texEpochIncomingWindowCapFactors hp _ _ (keptProtected (span+1) le_rfl (c.headA+Int.ofNat (span+1+i)))
      rw [h,cap _ bound]
      exact decide_eq_decide.mpr (by dsimp [span]; omega)
    have aLease (i : Nat) (hi : i≤used-1) : ownsA (z.headA+Int.ofNat i) ∧ writeAppend (z.headA+Int.ofNat i) := by
      refine ⟨?_,⟨i,by omega,rfl⟩⟩
      rw [az,Int.add_assoc,←castAdd]
      exact (leaseA _ (by dsimp [span]; omega)).1
    have bLease (i : Nat) (hi : i≤used-1) : ownsB (texActualDetectorCaptureAddress false z.headB i) := by
      change ownsB (z.headB+Int.ofNat i)
      rw [zB]
      change ownsB (W+Int.ofNat (7*m+1)+Int.ofNat i)
      rw [Int.add_assoc,←castAdd]
      exact leaseB _ (by omega)
    obtain ⟨aEarly,aMode,aHead,bHead,aRaw,aData,aVisits,aProtected,aOther,aOutside⟩ :=
      texOriginalActualShiftAppendSaved hp hd hh hr E lane hg false (texEpochSlotOneWindowCap (p:=p) (a:=a))
        z (used-1) rfl aCap ownsA ownsB writeAppend aLease bLease
    have time : used-1+1=used := by omega
    rw [time] at aEarly aMode aHead bHead aRaw aData aVisits aOutside
    refine ⟨aEarly,aMode,?_,?_,aRaw.trans zRaw,?_,aVisits,?_,?_,?_⟩
    · rw [aHead,az,Int.add_assoc,←castAdd,show span+1+(used-1)=6*m by dsimp [span]; omega]
    · rw [bHead,zB]; rfl
    · intro i hi
      have h := aData i (by omega)
      rw [az,Int.add_assoc,←castAdd,zRaw,zB] at h
      exact h
    · intro v; rw [←congrFun zTape v]; exact aProtected used v
    · intro j hj v; rw [←congrFun zTape v]; exact aOther j hj used v
    · intro v hv; exact (aOutside used le_rfl v hv).trans (congrArg (fun t=>t v) zTape)
  have sMode : sStop.state=1 := congrArg Configuration.state sEq
  have isBranch : rStop.state=1∨rStop.state=2 := by rw [mode]; split <;> simp
  have needAppend (h : rStop.state=2) : 0<used ∧ run append z used=aStop ∧ aStop.state=1 ∧
      ∀ t<used,(run append z t).state≠1 := by
    have pos : 0<used := by
      by_contra no
      have eq : used=0 := by omega
      rw [mode,ite_eq_left eq] at h
      contradiction
    have a := appendCert pos
    exact ⟨pos,rfl,a.2.1,fun t ht=>by rw [a.1 t ht]; decide⟩
  have actual := texOriginalActualShiftStageSuffixBranches retain seek append c entry (span+1) (m+2) used
    (Nat.succ_pos _) (by omega) rStop rfl early isBranch sStop rfl seekRun.1 sMode aStop needAppend
    ownsA ownsB visits seekRun.2.2 (fun h=>by
      have pos:0<used := (needAppend h).1
      exact (appendCert pos).2.2.2.2.2.2.1)
  have clock : (span+1)+(m+2)+(if rStop.state=1 then 0 else used)=paid := by
    rw [mode]; dsimp [paid]
    by_cases empty : used=0 <;> simp [empty]
  rw [clock] at actual
  obtain ⟨first,exactEnd,globalVisits,bothEarly⟩ := actual
  change (∀ t<paid,(R t).state≠(if rStop.state=1 then
    phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceNewCfg 3 sStop)) else phaseSpliceNewCfg 7 aStop).state) at first
  change y=(if rStop.state=1 then phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceNewCfg 3 sStop)) else phaseSpliceNewCfg 7 aStop) at exactEnd
  by_cases empty : used=0
  · have stopOne : rStop.state=1 := mode.trans (ite_eq_left empty)
    rw [ite_eq_left stopOne] at first exactEnd
    have spanEq : span=6*m := by dsimp [span]; rw [empty,Nat.sub_zero]
    have endState : (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceNewCfg 3 sStop))).state=(4:Fin 9) := by
      change phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (phaseSpliceNewMode 3 sStop.state))=4
      exact congrArg (fun q : Fin 2=>phaseSpliceOldMode 2 (phaseSpliceOldMode 2 (phaseSpliceNewMode 3 q))) sMode
    rw [endState] at first
    have tape : y.tapeA=rStop.tapeA := by
      rw [exactEnd]
      change sStop.tapeA=rStop.tapeA
      exact congrArg Configuration.tapeA sEq
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,globalVisits,bothEarly⟩
    · intro t ht; rw [ite_eq_left empty]; exact first t ht
    · rw [exactEnd,ite_eq_left empty]; exact endState
    · rw [exactEnd]
      change sStop.headA=c.headA+Int.ofNat (6*m)
      have h:=xA
      rw [ite_eq_left empty,Nat.add_zero,spanEq] at h
      exact (congrArg Configuration.headA sEq).trans h
    · rw [exactEnd]
      change sStop.headB=S+Int.ofNat (used-1)
      rw [empty,Nat.zero_sub,show S+Int.ofNat 0=S from Int.add_zero _]
      exact congrArg Configuration.headB sEq
    · rw [exactEnd]
      change sStop.tapeB=c.tapeB
      exact congrArg Configuration.tapeB sEq
    · intro i hi
      have inside:i≤span:=by rw [spanEq]; exact hi
      have ib:i≤6*m-used:=by rw [empty,Nat.sub_zero]; exact hi
      rw [tape,ite_eq_left inside]
      exact data i ib
    · intro i hi; rw [tape]; exact (texEpochIncomingWindowCapFactors hp _ _ (keptProtected (span+1) le_rfl _)).trans (cap i hi)
    · intro v; rw [tape]; exact keptProtected (span+1) le_rfl v
    · intro j hj v; rw [tape]; exact other (span+1) le_rfl j hj v
    · intro v hv; rw [tape]; exact outside (span+1) le_rfl v hv
  · have pos : 0<used := Nat.pos_of_ne_zero empty
    have stopNot : rStop.state≠1 := by rw [mode,ite_eq_right empty]; decide
    rw [ite_eq_right stopNot] at first exactEnd
    obtain ⟨_,am,aa,bb,raw,ink,_,aProtected,aOther,aOutside⟩ := appendCert pos
    have endState : (phaseSpliceNewCfg 7 aStop).state=(8:Fin 9) :=
      congrArg (phaseSpliceNewMode 7) am
    rw [endState] at first
    have tape : y.tapeA=aStop.tapeA := by
      rw [exactEnd]
      rfl
    have writeSubset (v : Int) (write : writeAppend v) : writesA v := by
      obtain ⟨i,hi,eq⟩ := write
      rw [eq,zA,ite_eq_right empty,Int.add_assoc,←castAdd]
      exact (leaseA _ (by dsimp [span]; omega)).2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,globalVisits,bothEarly⟩
    · intro t ht; rw [ite_eq_right empty]; exact first t ht
    · rw [exactEnd,ite_eq_right empty]; exact endState
    · rw [exactEnd]; exact aa
    · rw [exactEnd]; exact bb
    · rw [exactEnd]; exact raw
    · intro i hi
      rw [tape]
      by_cases inside : i≤span
      · rw [ite_eq_left inside]
        have off : ¬writeAppend (c.headA+Int.ofNat i) := by
          rintro ⟨j,hj,eq⟩
          rw [zA,ite_eq_right empty] at eq
          change c.headA+(i:Int)=c.headA+((span+1:Nat):Int)+(j:Int) at eq
          omega
        rw [aOutside _ off]
        exact data i inside
      · rw [ite_eq_right inside]
        have idx : span+1+(i-(span+1))=i := by omega
        have h := ink (i-(span+1)) (by dsimp [span] at *; omega)
        rw [idx] at h
        exact h
    · intro i hi; rw [tape]
      exact (texEpochIncomingWindowCapFactors hp _ _ ((aProtected _).trans (keptProtected (span+1) le_rfl _))).trans (cap i hi)
    · intro v; rw [tape]; exact (aProtected v).trans (keptProtected (span+1) le_rfl v)
    · intro j hj v; rw [tape]; exact (aOther j hj v).trans (other (span+1) le_rfl j hj v)
    · intro v hv; rw [tape]; exact (aOutside v (fun h=>hv (writeSubset v h))).trans (outside (span+1) le_rfl v hv)

end TwoTapes.Physical.Preparation
