module
public import WindowTexActualFirstReturnShortCapMeasuredMaterial
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexActualEpochClearGuidesOnMeasuredRows
public import WindowTexOriginalActualPhaseSpliceUnhit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal 12-state K=1 raw cap bank lifted through its existing
guide plane, with exactly its first paint row (local mode2)
authoring the original temporary mirror-high at the scanned B
address. The state, raw body, motions and A write are identical.
No extra tick or mode is introduced. -/
def texActualFirstReturnMirroredShortCapTableMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin b→Bool) (lowA : Fin a→Bool) :
    Table 12 a (TexEpochRecordGuideSize r*b) :=
  let old:=texActualFirstReturnResetBankMaterial 1 put loB hiB lowA
  let lifted:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) old
  fun q x y=>
    let row:=lifted q x y
    if q=2 then ⟨row.state,row.writeA,texEpochMirrorHighStamp D hg row.writeB true,row.moveA,row.moveB⟩ else row

theorem texActualFirstReturnMirroredShortCapProjectsMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin b→Bool) (lowA : Fin a→Bool) :
    TexEpochGuideRowsProject hg (texActualFirstReturnResetBankMaterial 1 put loB hiB lowA)
      (texActualFirstReturnMirroredShortCapTableMaterial D hg put loB hiB lowA) := by
  intro q x y
  let old:=texActualFirstReturnResetBankMaterial 1 put loB hiB lowA
  let lifted:=texOriginalFixedGuidePlaneOldTable (texEpochRecordGuidePos hg) old
  let row:=lifted q x y
  have exactRow:=texEpochEchoGuideLiftProjects hg old q x y
  unfold texActualFirstReturnMirroredShortCapTableMaterial
  dsimp only
  by_cases stamp : q=2
  · rw [ite_eq_left stamp]
    have raw := (texEpochMirrorHighStampFields D hg row.writeB true).2.2.2
    change old q x (stationarySlotOld (texEpochRecordGuidePos hg) y)=
      ⟨row.state,row.writeA,stationarySlotOld (texEpochRecordGuidePos hg) (texEpochMirrorHighStamp D hg row.writeB true),row.moveA,row.moveB⟩
    rw [raw]
    exact exactRow
  · rw [ite_eq_right stamp]
    exact exactRow

/-- Once the real first paint mode has been reached, the literal
old cap bank cannot enter it again. The later paint and home banks
are in separate higher static mode ranges. -/
theorem texActualFirstReturnShortCapNoReturnToPaintEntryMaterial {a b : Nat}
    (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool) (lowA : Fin a→Bool)
    (q : Fin 12) (x : Fin a) (y : Fin b) (entered : 2≤q.val) :
    2<(texActualFirstReturnResetBankMaterial 1 put lo hi lowA q x y).state.val := by
  unfold texActualFirstReturnResetBankMaterial phaseSpliceTable
  by_cases old : q.val<3+2
  · rw [dite_eq_left old]
    dsimp only
    by_cases handoff : (⟨q.val,old⟩ : Fin (3+2))=phaseSpliceNewMode 3 (Fin.last 1)
    · rw [ite_eq_left handoff]
      change 2<3+2+_
      omega
    · rw [ite_eq_right handoff]
      change 2<(texActualFirstReturnPaintBankMaterial 1 put lo hi ⟨q.val,old⟩ x y).state.val
      unfold texActualFirstReturnPaintBankMaterial phaseSpliceTable
      by_cases pre : q.val<3
      · rw [dite_eq_left pre]
        dsimp only
        have atGate : (⟨q.val,pre⟩ : Fin 3)=2 := Fin.ext (by change q.val=2; omega)
        rw [ite_eq_left atGate]
        change 2<3+_
        omega
      · rw [dite_eq_right pre]
        change 2<3+_
        omega
  · rw [dite_eq_right old]
    change 2<3+2+_
    omega

/-- The actual first paint row is reached at paid tick2, with B at
the real caller short-high address Bc−2. Before that tick the
two-left bank has not reached state2, and no later raw cap step
can return to it. -/
theorem texActualFirstReturnShortCapPaintEntryTraceMaterial {a b : Nat}
    (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool) (lowA : Fin a→Bool)
    (c : Configuration 3 a b) (entry : c.state=0) :
    let T:=texActualFirstReturnResetBankMaterial 1 put lo hi lowA
    let R:=run T (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c))
    (R 2).state=2 ∧ (R 2).headB=c.headB-2 ∧
    (∀ t,(R t).state=2→t=2) := by
  intro T R
  let left:=texActualFirstReturnTwoLeftTableMaterial (a:=a) (b:=b)
  let pass:=texSlotKNavTable 1 put lo hi
  let paint:=texActualFirstReturnPaintBankMaterial 1 put lo hi
  let homes:=texActualFirstReturnHomesBankMaterial lowA hi
  let leftRun:=run left c
  let P:=run paint (phaseSpliceOldCfg 2 c)
  have two:=texActualFirstReturnTwoLeftMeasuredMaterial c entry (fun _=>True) (fun _=>True) True.intro (fun _ _=>True.intro)
  have hit : (leftRun 2).state=2 := congrArg Configuration.state two.2.1
  have phase:=runPhaseSpliceAtFirst left pass 2 0 c 2 hit two.1
  have oldPrefix (t : Nat) (ht : t≤2) : P t=phaseSpliceOldCfg 2 (leftRun t) := phase.1 t ht
  have avoids (t : Nat) (ht : t<2) : (P t).state≠phaseSpliceNewMode 3 (Fin.last 1) := by
    rw [oldPrefix t ht.le]
    intro bad
    have v:=congrArg Fin.val bad
    change (leftRun t).state.val=4 at v
    have lim:=(leftRun t).state.isLt
    omega
  have outer:=texOriginalActualPhaseSpliceUnhit paint homes (phaseSpliceNewMode 3 (Fin.last 1)) 0
    (phaseSpliceOldCfg 2 c) 2 avoids
  have reached (t : Nat) (ht : t≤2) : R t=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 (leftRun t)) := by
    have h : R t=phaseSpliceOldCfg 7 (P t) := outer t ht
    rw [h,oldPrefix t ht]
  have state2 : (R 2).state=2 := by
    rw [reached 2 le_rfl]
    exact congrArg (fun z : Fin 3=>phaseSpliceOldMode 7 (phaseSpliceOldMode 2 z)) hit
  have head2 : (R 2).headB=c.headB-2 := by
    rw [reached 2 le_rfl]
    exact congrArg Configuration.headB two.2.1
  have beyond (i : Nat) : 2+i>2→2<(R (2+i)).state.val := by
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _
      have earlier : 2≤(R (2+i)).state.val := by
        by_cases z : i=0
        · subst i
          change 2≤(R 2).state.val
          rw [state2]
          decide
        · exact Nat.le_of_lt (ih (by omega))
      change 2<(T (R (2+i)).state ((R (2+i)).tapeA (R (2+i)).headA) ((R (2+i)).tapeB (R (2+i)).headB)).state.val
      exact texActualFirstReturnShortCapNoReturnToPaintEntryMaterial put lo hi lowA _ _ _ earlier
  refine ⟨state2,head2,?_⟩
  intro t eq
  by_contra other
  by_cases pre : t<2
  · rw [reached t pre.le] at eq
    have v:=congrArg Fin.val eq
    change (leftRun t).state.val=2 at v
    exact two.1 t pre (Fin.ext v)
  · let i:=t-2
    have clock : 2+i=t := by dsimp [i]; omega
    have h:=beyond i (by omega)
    rw [clock,eq] at h
    exact (by decide : ¬ 2<(2:Fin 12).val) h

end TwoTapes.Physical.Preparation
