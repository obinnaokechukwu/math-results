module
public import WindowTexActualR6EnlargedCleanGuidedStartupPaidStepFieldsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualMirrorEventsOfMeasuredDepositModesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact actual enlarged deposit guide fields. Selected
placement is disjoint from deposit events. After deposit,
a nonplacement nondeposit row outside the actual pre-clear
range holds the complete guide payload even at mirror-high. -/
theorem texActualR6EnlargedCleanGuidedDepositPaidFieldsMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (c : Configuration q (2*a) (TexEpochRecordGuideSize g*b)) :
    let base:=texActualSelectedMirrorDepositBase blocks
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let out:=step T c
    let w:=out.tapeB c.headB
    let last:=decide (out.state.val=base+1)
    (texActualSelectedMirrorDepositOutput base c.state out.state=true →
      texEpochRecordLeftRead hg w=last ∧
      (∀ l,texEpochLaneGuideRead D hg w l=(decide (l=Fin.last k)&&last)) ∧
      texEpochMirrorHighMarker D hg w=last) ∧
    (texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state=none →
      texActualSelectedMirrorDepositOutput base c.state out.state=false →
      texActualSelectedMirrorPreClearModeMaterial blocks out.state=false →
      stationarySlotPayload (texEpochRecordGuidePos hg) w=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB c.headB)) := by
  intro base T out w last
  let x:=c.tapeA c.headA
  let y:=c.tapeB c.headB
  let rawA:=texActualSelectedOuterAOldTable raw
  let G:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) rawA
  let row:=G c.state x y
  let clean:=texActualStartupMirrorCleanStampTableMaterial D hg rawA base (texActualSelectedMirrorPreClearModeMaterial blocks)
  let old:=clean c.state x y
  have rows:=texActualEnlargedPlacementLocalGuideRowsProjectMaterial D hg 146 blocks shortLow rawA clean
    (texActualStartupMirrorCleanStampProjectsMaterial D hg rawA base (texActualSelectedMirrorPreClearModeMaterial blocks))
  have state : row.state=out.state :=
    congrArg (fun r : Instruction q (2*a) b=>r.state) (rows c.state x y)
  have oldState : old.state=row.state := rfl
  have write : w=(T c.state x y).writeB := by
    change overwrite c.tapeB c.headB (T c.state x y).writeB c.headB=_
    simp only [overwrite,ite_true]
  have noBlockWrite (noneBlock : texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state=Option.none) :
      w=old.writeB := by
    rw [write]
    unfold T texActualR6EnlargedCleanGuidedFullStartupMaterial texActualEnlargedPlacementLocalGuideTableMaterial
    change (match texActualEnlargedPlacementProducedBlockMaterial 146 blocks old.state with
      | Option.none=>old
      | some j=>⟨old.state,old.writeA,texActualEnlargedLocalGuidePutMaterial D hg old.writeB
          (decide (j=0)&&shortLow x) (decide (j=6)&&shortLow x),old.moveA,old.moveB⟩).writeB=_
    rw [oldState,state,noneBlock]
  constructor
  · intro hit
    have noneBlock : texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state=Option.none := by
      cases H : texActualEnlargedPlacementProducedBlockMaterial 146 blocks out.state with
      | none=>rfl
      | some j=>
        have exactMode:=texActualEnlargedPlacementProducedBlockExactMaterial 146 blocks j out.state H
        have below : out.state.val<base := by
          unfold base texActualSelectedMirrorDepositBase
          rcases exactMode.2 with h|h <;> omega
        unfold texActualSelectedMirrorDepositOutput at hit
        have h:=of_decide_eq_true hit
        omega
    have stamp : old.writeB=texEpochMirrorHighStamp D hg row.writeB last := by
      unfold old clean texActualStartupMirrorCleanStampTableMaterial
      change (if texActualSelectedMirrorDepositOutput base c.state row.state
        then texEpochMirrorHighStamp D hg row.writeB (decide (row.state.val=base+1))
        else if texActualSelectedMirrorPreClearModeMaterial blocks row.state
          then texEpochTemporaryMirrorEraseMaterial D hg row.writeB else row.writeB)=_
      rw [state,ite_eq_left hit]
    rw [noBlockWrite noneBlock,stamp]
    have fields:=texEpochMirrorHighStampFields D hg row.writeB last
    exact ⟨fields.2.1,fields.2.2.1,fields.1⟩
  · intro noneBlock noDep noPre
    have same : old.writeB=row.writeB := by
      unfold old clean texActualStartupMirrorCleanStampTableMaterial
      change (if texActualSelectedMirrorDepositOutput base c.state row.state
        then texEpochMirrorHighStamp D hg row.writeB (decide (row.state.val=base+1))
        else if texActualSelectedMirrorPreClearModeMaterial blocks row.state
          then texEpochTemporaryMirrorEraseMaterial D hg row.writeB else row.writeB)=_
      rw [state,noDep,ite_eq_right (by decide : (false:Bool)≠true),noPre,ite_eq_right (by decide : (false:Bool)≠true)]
    rw [noBlockWrite noneBlock,same]
    unfold row G texOriginalFixedGuidePlaneOldTable
    dsimp only
    exact stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation

/-- Exact actual short deposit author and post-deposit field
custody on the new selected table. Both true physical guide
fields are clear on every ordinary deposit cell, and only
the genuine final cell is mirror-high. This is stronger than
a statement about the conjunction alone. -/
theorem texActualR6EnlargedCleanGuidedDepositChartFromModesMaterial {q a b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g) (blocks : Nat)
    (raw : Table q a b) (shortLow : Fin (2*a)→Bool)
    (seed : Configuration q (2*a) (TexEpochRecordGuideSize g*b))
    (B0 : Int) (m cut paid : Nat) (fits : cut+m≤paid) :
    let base:=texActualSelectedMirrorDepositBase blocks
    let old:=run (texActualSelectedOuterStartupTable hg raw) seed
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg blocks raw shortLow
    let R:=run T seed
    (∀ t≤cut,(old t).state.val<base ∨ (base+4≤(old t).state.val ∧ (old t).state.val<base+13)) →
    (∀ i<m,(old (cut+i)).headB=B0+Int.ofNat i ∧
      (old (cut+i+1)).state.val=(if i+1=m then base+1 else base)) →
    (∀ t,cut+m<t→t≤paid→
      (base+2≤(old t).state.val ∧ (old t).state.val<base+4) ∨ base+13≤(old t).state.val) →
    ∀ i<m,let z:=B0+Int.ofNat i
      texEpochRecordLeftRead hg ((R paid).tapeB z)=decide (i+1=m) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R paid).tapeB z) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
      texEpochMirrorHighMarker D hg ((R paid).tapeB z)=decide (i+1=m) := by
  intro base old T R before scan after i hi z
  have state (t : Nat) : (R t).state=(old t).state :=
    (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.1
  have head (t : Nat) : (R t).headB=(old t).headB :=
    (texActualR6EnlargedCleanGuidedFullStartupProjectionMaterial D hg blocks raw shortLow seed t).2.2.2.2.1
  have beforeMode (t : Nat) (ht:t≤cut) : (old t).state.val<base ∨ base+2≤(old t).state.val := by
    rcases before t ht with low|high
    · exact Or.inl low
    · exact Or.inr (by omega)
  have afterMode (t : Nat) (ht:cut+m<t) (within:t≤paid) : base+2≤(old t).state.val := by
    rcases after t ht within with rewind|append <;> omega
  have events:=texActualMirrorEventsOfMeasuredDepositModesMaterial (texActualSelectedOuterStartupTable hg raw) seed
    base cut m paid B0 fits beforeMode scan afterMode
  let author:=cut+i
  have address : (R author).headB=z := (head author).trans (scan i hi).1
  have event : texActualSelectedMirrorDepositOutput base (R author).state (R (author+1)).state=true := by
    rw [state author,state (author+1)]
    exact (events.2.1 i hi).2.1
  have last : decide ((R (author+1)).state.val=base+1)=decide (i+1=m) := by
    rw [state (author+1)]
    exact (events.2.1 i hi).2.2
  let Good (t : Nat) : Prop :=
    texEpochRecordLeftRead hg ((R t).tapeB z)=decide (i+1=m) ∧
    (∀ l,texEpochLaneGuideRead D hg ((R t).tapeB z) l=(decide (l=Fin.last k)&&decide (i+1=m))) ∧
    texEpochMirrorHighMarker D hg ((R t).tapeB z)=decide (i+1=m)
  have written : Good (author+1) := by
    have fields:=(texActualR6EnlargedCleanGuidedDepositPaidFieldsMaterial D hg blocks raw shortLow (R author)).1 event
    change texEpochRecordLeftRead hg ((R (author+1)).tapeB ((R author).headB))=decide ((R (author+1)).state.val=base+1) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R (author+1)).tapeB ((R author).headB)) l=
        (decide (l=Fin.last k)&&decide ((R (author+1)).state.val=base+1))) ∧
      texEpochMirrorHighMarker D hg ((R (author+1)).tapeB ((R author).headB))=decide ((R (author+1)).state.val=base+1) at fields
    rw [address,last] at fields
    exact fields
  have preserve (t : Nat) (late : author+1≤t) (within : t<paid) (good : Good t) : Good (t+1) := by
    by_cases same : z=(R t).headB
    · have post : cut+m≤t := by
        by_contra early
        let j:=t-cut
        have hj : j<m := by dsimp [j,author] at *; omega
        have date : cut+j=t := by dsimp [j,author] at *; omega
        have atB:=(head (cut+j)).trans (scan j hj).1
        rw [date] at atB
        have coord : B0+Int.ofNat i=B0+Int.ofNat j := same.trans atB
        have eq : i=j := Int.ofNat_inj.mp (Int.add_left_cancel coord)
        dsimp [author] at late
        omega
      have noDep : texActualSelectedMirrorDepositOutput base (R t).state (R (t+1)).state=false := by
        rw [state t,state (t+1)]
        exact events.2.2 t post within
      have noPre : texActualSelectedMirrorPreClearModeMaterial blocks (R (t+1)).state=false := by
        rw [state (t+1)]
        exact texActualSelectedMirrorPreClearModeOffPostMaterial blocks _ (after (t+1) (by omega) (by omega))
      have noBlock : texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state=none := by
        cases h : texActualEnlargedPlacementProducedBlockMaterial 146 blocks (R (t+1)).state with
        | none=>rfl
        | some j=>
          have b:=texActualEnlargedPlacementProducedBlockExactMaterial 146 blocks j (R (t+1)).state h
          rw [state (t+1)] at b
          have above:=afterMode (t+1) (by omega) (by omega)
          unfold base texActualSelectedMirrorDepositBase at above
          rcases b.2 with low|high <;> omega
      have payload:=(texActualR6EnlargedCleanGuidedDepositPaidFieldsMaterial D hg blocks raw shortLow (R t)).2 noBlock noDep noPre
      change stationarySlotPayload (texEpochRecordGuidePos hg) ((R (t+1)).tapeB ((R t).headB))=
        stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB ((R t).headB)) at payload
      rw [←same] at payload
      unfold Good at good ⊢
      unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead at good ⊢
      rw [payload]
      exact good
    · have held : (R (t+1)).tapeB z=(R t).tapeB z :=
        (texActualR6EnlargedCleanGuidedStartupPaidStepFieldsMaterial D hg blocks raw shortLow (R t)).2.2 z same
      unfold Good at good ⊢
      rw [held]
      exact good
  have all (j : Nat) (within : author+1+j≤paid) : Good (author+1+j) := by
    induction j with
    | zero => exact written
    | succ j ih => exact preserve (author+1+j) (by omega) (by omega) (ih (by omega))
  have H:=all (paid-(author+1)) (by dsimp [author]; omega)
  rw [show author+1+(paid-(author+1))=paid by dsimp [author]; omega] at H
  exact H

end TwoTapes.Physical.Preparation
