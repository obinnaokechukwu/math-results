module
public import WindowTexOriginalSaveIncomingLaneMeasured
public import WindowTexActualDetectorActualBSharedRecordMaterial
public import WindowTexActualSuccessShiftMirrorRawControlMaterial
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexActualEpochLaneGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real selected-lane saved incoming strip on the unchanged
chosen physical carrier. The source lens is the actual slot
incoming glyph, valid prefix and measured end field, not the
moving window's staging payload by fiat. The destination is its
disjoint local saved band, so validity in the local scratch tuple
does not modify any virtual head mark in W. -/
theorem texEpochActualSaveIncomingLane {a p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (guidePos : 0<r)
    (incoming : Fin a→Fin g) (valid lastA : Fin a→Bool) (filler : Fin g)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m used : Nat) (pos : 0<m) (_fit : used≤m) (entry : c.state=0)
    (chart : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      valid x=decide (i<used) ∧ lastA x=decide (i+1=m))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let raw := texOriginalSaveIncomingLaneTable hp hd hh hr E lane incoming valid lastA filler
    let T := texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos guidePos) raw
    let R := run T c
    let y := R m
    let field := fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos guidePos) w) j
    (∀ t<m,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (m-1) ∧ y.headB=c.headB+Int.ofNat (m-1) ∧
    y.tapeA=c.tapeA ∧
    (∀ i<m,field (y.tapeB (c.headB+Int.ofNat i)) lane=
      (if i<used then incoming (c.tapeA (c.headA+Int.ofNat i)) else filler,decide (i<used))) ∧
    (∀ j≠lane,∀ z,field (y.tapeB z) j=field (c.tapeB z) j) ∧
    (∀ t≤m,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤m,∀ z,(∀ i<m,z≠c.headB+Int.ofNat i)→(R t).tapeB z=c.tapeB z) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos guidePos) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos guidePos) (c.tapeB z))) := by
  intro raw T R y field
  let seed := texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos guidePos) c
  let Q := run raw seed
  have frames := texOriginalSaveIncomingLaneMeasured hp hd hh hr E lane incoming valid lastA filler
    m pos seed entry (fun i hi=>(chart i hi).2) ownsA ownsB writesB leaseA leaseB
  have same (t : Nat) := texOriginalFixedGuidePlaneOldRun (texEpochRecordGuidePos guidePos) raw c t
  have rawWord (t : Nat) (z : Int) : stationarySlotOld (texEpochRecordGuidePos guidePos) ((R t).tapeB z)=
      (Q t).tapeB z := congrArg (fun x=>x.tapeB z) (same t).1
  have full := (same m).1
  obtain ⟨mode,atA,atB,heldA,_,_,ink,outside⟩ := frames m (Nat.le_refl _)
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at atA atB
  have selected (i : Nat) (hi : i<m) (j : Fin k) :
      field (y.tapeB (c.headB+Int.ofNat i)) j=
        if j=lane then
          (if i<used then incoming (c.tapeA (c.headA+Int.ofNat i)) else filler,decide (i<used))
        else field (c.tapeB (c.headB+Int.ofNat i)) j := by
    let x := c.tapeA (c.headA+Int.ofNat i)
    let z := c.headB+Int.ofNat i
    let w := stationarySlotOld (texEpochRecordGuidePos guidePos) (c.tapeB z)
    let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
    let v : Fin g × Bool := (if valid x then incoming x else filler,valid x)
    let dst := texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp body)
    have write : (Q m).tapeB z=
      texOriginalSharedRecordPut hp hd hh hr w dst (stationaryTaggedSlotLast body) := ink i hi
    have lex := (texOriginalSharedRecordPutFields hp hd hh hr w dst (stationaryTaggedSlotLast body)).1
    have data := (stationaryTaggedSlotPutFields hp body dst (stationaryTaggedSlotLast body)).2.1
    change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos guidePos) (y.tapeB z)) j=_
    rw [rawWord,write]
    unfold texActualDetectorRawBLaneWord
    rw [lex,data]
    have law := texOriginalWriteRetainedTrackFields E lane j v (stationaryTaggedSlotData hp body)
    have vv : v=(if i<used then incoming x else filler,decide (i<used)) := by
      have seen : valid x=decide (i<used) := (chart i hi).1
      calc
        v=(fun validBit : Bool=>(if validBit then incoming x else filler,validBit)) (valid x) := rfl
        _=(fun validBit : Bool=>(if validBit then incoming x else filler,validBit)) (decide (i<used)) :=
          congrArg (fun validBit : Bool=>(if validBit then incoming x else filler,validBit)) seen
        _=_ := by by_cases h : i<used <;> simp [h]
    rw [law,vv]
    rfl
  refine ⟨?_,(congrArg Configuration.state full).trans (mode.trans (ite_eq_left rfl)),
    (congrArg Configuration.headA full).trans atA,(congrArg Configuration.headB full).trans atB,
    (congrArg Configuration.tapeA full).trans heldA,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact (congrArg Configuration.state (same t).1).trans ((frames t (Nat.le_of_lt ht)).1.trans
      (ite_eq_right (Nat.ne_of_lt ht)))
  · intro i hi
    exact (selected i hi lane).trans (ite_eq_left rfl)
  · intro j ne z
    classical
    by_cases hit : ∃ i<m,z=c.headB+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩ := hit
      exact (selected i hi j).trans (ite_eq_right ne)
    · change texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos guidePos) (y.tapeB z)) j=_
      rw [rawWord,outside z (fun i hi eq=>hit ⟨i,hi,eq⟩)]
      rfl
  · intro t ht
    have relation := (same t).1
    have aEq := congrArg Configuration.headA relation
    have bEq := congrArg Configuration.headB relation
    obtain ⟨_,_,_,_,oa,ob,_,_⟩ := frames t ht
    exact ⟨aEq.symm ▸ oa,bEq.symm ▸ ob⟩
  · intro t ht z off
    apply (texEpochActualSlotSplit (texEpochRecordGuidePos guidePos)).injective
    apply Prod.ext
    · exact (rawWord t z).trans ((frames t ht).2.2.2.2.2.2.2 z
        (fun i hi=>off i (hi.trans_le ht)))
    · exact (same t).2 z
  · intro z
    classical
    rw [rawWord]
    by_cases hit : ∃ i<m,z=c.headB+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=hit
      let x:=c.tapeA (c.headA+Int.ofNat i)
      let w:=stationarySlotOld (texEpochRecordGuidePos guidePos) (c.tapeB (c.headB+Int.ofNat i))
      let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))
      let dst:=texOriginalWriteRetainedTrack E lane
        (if valid x then incoming x else filler,valid x) (stationaryTaggedSlotData hp body)
      have inkEq : (Q m).tapeB (c.headB+Int.ofNat i)=
        texOriginalSharedRecordPut hp hd hh hr w dst (stationaryTaggedSlotLast body) := ink i hi
      rw [inkEq]
      exact texEpochMirrorRawControlPutHeld hp hd hh hr w dst
    · rw [outside z (fun i hi eq=>hit ⟨i,hi,eq⟩)]
      rfl

end TwoTapes.Physical.Preparation
