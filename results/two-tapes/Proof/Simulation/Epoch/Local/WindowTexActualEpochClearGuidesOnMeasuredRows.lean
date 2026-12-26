module
public import WindowTexActualEpochGuidedLocalPlacementProjection
public import WindowTexOriginalFixedGuidePlaneOldRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Ordinary physical B view of the current once-fixed overlay.
Unlike the old echo-only lift, this projection permits the actual
outer lane-guide writes proved by the row property. -/
theorem texEpochGuideProjectedStep {q a b r : Nat} (hr : 0<r)
    (old : Table q a b) (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hr old actual)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) :
    texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hr) (step actual c)=
      step old (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hr) c) := by
  let row := actual c.state (c.tapeA c.headA) (c.tapeB c.headB)
  have exactRow := rows c.state (c.tapeA c.headA) (c.tapeB c.headB)
  change old c.state (c.tapeA c.headA) (stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB c.headB))=
    ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hr) row.writeB,row.moveA,row.moveB⟩ at exactRow
  unfold step texOriginalFixedGuidePlaneOldProject
  dsimp only
  rw [exactRow]
  have mapWrite : (fun z=>stationarySlotOld (texEpochRecordGuidePos hr)
      (overwrite c.tapeB c.headB row.writeB z))=
      overwrite (fun z=>stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z))
        c.headB (stationarySlotOld (texEpochRecordGuidePos hr) row.writeB) := by
    funext z
    by_cases same : z=c.headB
    · rw [same,overwrite,ite_eq_left rfl,overwrite,ite_eq_left rfl]
    · rw [overwrite,ite_eq_right same,overwrite,ite_eq_right same]
  rw [mapWrite]

theorem texEpochGuideProjectedRun {q a b r : Nat} (hr : 0<r)
    (old : Table q a b) (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hr old actual)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (t : Nat) :
    texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hr) (run actual c t)=
      run old (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hr) c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact (texEpochGuideProjectedStep hr old actual rows (run actual c t)).trans
      (congrArg (step old) ih)

/-- Clear every lane guide in the actual written B symbol, while
holding the independently authored record-left marker and the
entire original newly written packed B word. The input is a
genuine existing row bank; all states/motions/physical cost are
exactly the underlying old table. -/
def texEpochClearGuideAfterRow {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (actual : Table q a (TexEpochRecordGuideSize r*b)) :
    Table q a (TexEpochRecordGuideSize r*b) :=
  fun q x y =>
    let row := actual q x y
    ⟨row.state,row.writeA,texEpochLaneGuidePutAll D hr row.writeB (fun _=>false),row.moveA,row.moveB⟩

theorem texEpochClearGuideAfterRowProjects {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (old : Table q a b) (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hr old actual) :
    TexEpochGuideRowsProject hr old (texEpochClearGuideAfterRow D hr actual) := by
  intro q x y
  let row := actual q x y
  have same := (texEpochLaneGuidePutAllFields D hr row.writeB (fun _=>false)).2.2.1
  change old q x (stationarySlotOld (texEpochRecordGuidePos hr) y)=
    ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hr)
      (texEpochLaneGuidePutAll D hr row.writeB (fun _=>false)),row.moveA,row.moveB⟩
  rw [same]
  exact rows q x y

theorem texEpochEchoGuideLiftProjects {q a b r : Nat} (hr : 0<r)
    (old : Table q a b) :
    TexEpochGuideRowsProject hr old
      (texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hr) old) := by
  intro q x y
  let row := old q x (stationarySlotOld (texEpochRecordGuidePos hr) y)
  change row=⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hr)
    (stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hr) y) row.writeB),
    row.moveA,row.moveB⟩
  rw [stationarySlotOld_word]

/-- True all-prefix guide cleanup on the clear-overlay bank.
If a physical address has really been scanned by a paid row,
all guides there are false. No freshness or endpoint premise. -/
theorem texEpochClearGuideAllVisited {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (actual : Table q a (TexEpochRecordGuideSize r*b))
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) :
    let T := texEpochClearGuideAfterRow D hr actual
    let R := run T c
    ∀ t z,(∃ i<t,(R i).headB=z) →
      ∀ j,texEpochLaneGuideRead D hr ((R t).tapeB z) j=false := by
  intro T R t
  induction t with
  | zero => intro z seen; obtain ⟨i,h,_⟩ := seen; exact (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    intro z seen j
    let x := R t
    let row := actual x.state (x.tapeA x.headA) (x.tapeB x.headB)
    change texEpochLaneGuideRead D hr
      (overwrite x.tapeB x.headB (texEpochLaneGuidePutAll D hr row.writeB (fun _=>false)) z) j=false
    by_cases atHead : z=x.headB
    · rw [atHead,overwrite,ite_eq_left rfl]
      exact (texEpochLaneGuidePutAllFields D hr row.writeB (fun _=>false)).1 j
    · rw [overwrite,ite_eq_right atHead]
      apply ih z _ j
      obtain ⟨i,hi,hz⟩ := seen
      have early : i<t := by
        by_contra no
        have eq : i=t := by omega
        subst i
        exact atHead hz.symm
      exact ⟨i,early,hz⟩

/-- Real paid scan coverage of an original bank transports to its
actual outer-guide clear version by the exact row projection. -/
theorem texEpochClearGuideForMeasuredOldVisits {q a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (old : Table q a b)
    (actual : Table q a (TexEpochRecordGuideSize r*b))
    (rows : TexEpochGuideRowsProject hr old actual)
    (c : Configuration q a (TexEpochRecordGuideSize r*b)) (paid : Nat)
    (z : Int) (visited : ∃ i<paid,
      (run old (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hr) c) i).headB=z) :
    ∀ j,texEpochLaneGuideRead D hr
      ((run (texEpochClearGuideAfterRow D hr actual) c paid).tapeB z) j=false := by
  apply texEpochClearGuideAllVisited D hr actual c paid z
  obtain ⟨i,hi,atZ⟩ := visited
  let clear := texEpochClearGuideAfterRow D hr actual
  have same := texEpochGuideProjectedRun hr old clear
    (texEpochClearGuideAfterRowProjects D hr old actual rows) c i
  exact ⟨i,hi,(congrArg Configuration.headB same).trans atZ⟩

end TwoTapes.Physical.Preparation
