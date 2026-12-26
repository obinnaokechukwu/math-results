module
public import WindowTexOriginalActualSavedLeftSeekThenRetire
public import WindowTexOriginalActualFitFlagPaidRows
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two actual physical flag rows. The fixed caller dispatch
chooses the emitted variant only after the complete successful
shift; the false variant is the first nonemitted marker.
Neither uses a logical head mark or ancestor tagged-last. -/
def texOriginalActualPostShiftFlagTable {a b : Nat} (emitted : Bool) : Table 2 (2*a) b :=
  fun q x y=>if q=0 then ⟨1,stationarySlotWord (if emitted then (0:Fin 2) else 1)
      (stationarySlotOld (by decide : 0<2) x),y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualPostShiftFlagPaid {a b : Nat} (emitted : Bool) (c : Configuration 2 (2*a) b)
    (entry : c.state=0) (Aj : Int) (atA : c.headA=Aj)
    (ownsA ownsB writesA : Int→Prop) (grant : ownsA Aj∧writesA Aj) (park : ownsB c.headB) :
    let T:=texOriginalActualPostShiftFlagTable emitted
    let y:=run T c 1
    TexOriginalMeasuredWriteBank T c 1 y ownsA ownsB ∧ y.state=1 ∧
    y.headA=Aj ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA Aj)=(if emitted then (0:Fin 2) else 1) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠Aj→y.tapeA z=c.tapeA z) := by
  intro T y
  let w:=stationarySlotWord (if emitted then (0:Fin 2) else 1) (stationarySlotOld (by decide : 0<2) (c.tapeA Aj))
  have echo:overwrite c.tapeB c.headB (c.tapeB c.headB)=c.tapeB:=by funext z; by_cases eq:z=c.headB <;> simp [overwrite,eq]
  have pose:y=⟨1,overwrite c.tapeA Aj w,c.tapeB,Aj,c.headB⟩:=by
    change step T c=_
    unfold step
    dsimp [T,texOriginalActualPostShiftFlagTable]
    rw [entry,ite_eq_left rfl,atA,echo]
    simp [Motion.delta,w]
  have exterior(z : Int)(ne:z≠Aj):y.tapeA z=c.tapeA z:=by rw [pose]; simp [overwrite,ne]
  refine ⟨⟨?_,rfl,?_⟩,?_,?_,?_,?_,?_,?_,exterior⟩
  · intro t ht
    have zero : t=0 := by omega
    subst t
    change c.state≠y.state
    rw [pose,entry]
    change (0:Fin 2)≠1
    decide
  · intro t ht
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · exact ⟨atA.symm ▸ grant.1,park⟩
    · change ownsA y.headA ∧ ownsB y.headB
      rw [pose]
      exact ⟨grant.1,park⟩
  · rw [pose]
  · rw [pose]
  · rw [pose]
  · rw [pose]
  · rw [pose]
    change stationarySlotPayload (by decide : 0<2) (overwrite c.tapeA Aj w Aj)=_
    rw [overwrite,ite_eq_left rfl]
    exact stationarySlotPayload_word (by decide) _ _
  · intro z
    by_cases eq:z=Aj
    · subst z
      rw [pose]
      change stationarySlotOld (by decide : 0<2) (overwrite c.tapeA Aj w Aj)=_
      rw [overwrite,ite_eq_left rfl]
      exact stationarySlotOld_word (by decide) _ _
    · rw [exterior z eq]

/-- After either actual tested stop, retire the live saved
marker before any reused record-left search, then pay the
independent slot flag. Last-child stop has a distinct one-row
flag route and must not use this bank if no saved strip was
authored. -/
theorem texOriginalActualRetireSavedAndFlag {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (emitted : Bool)
    (c : Configuration 2 (2*a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (Aj W : Int) (m : Nat) (mp : 0<m) (atA : c.headA=Aj) (atWall : c.headB=W+Int.ofNat (6*m))
    (chart : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop) (grantA : ownsA Aj∧writesA Aj)
    (lease : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i))
    (grantB : writesB (W+Int.ofNat (7*m+1))) :
    let retire:=phaseSpliceTable (texOriginalActualSavedLeftSeekRows (a:=2*a) hg)
      (texOriginalActualSavedLeftRows (a:=2*a) hg false) (1:Fin 2) (0:Fin 2)
    let flag:=texOriginalActualPostShiftFlagTable (a:=a) (b:=TexEpochRecordGuideSize r*b) emitted
    let T:=phaseSpliceTable retire flag (3:Fin 4) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)
    let paid:=m+3+1
    let y:=run T seed paid
    let S:=W+Int.ofNat (7*m+1)
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=5 ∧
    y.headA=Aj ∧ y.headB=S ∧ texEpochRecordLeftRead hg (y.tapeB S)=false ∧
    stationarySlotPayload (by decide : 0<2) (y.tapeA Aj)=(if emitted then (0:Fin 2) else 1) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,z≠Aj→y.tapeA z=c.tapeA z) ∧
    (∀ z,z≠S→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro retire flag T seed paid y S
  obtain ⟨rEarly,rMode,rA,rB,rTape,rClear,rOff,rGuide,rRaw,rVisit⟩:=
    texOriginalActualSavedLeftSeekThenRetire D hg c entry W m mp atWall chart ownsA ownsB writesB
      (atA.symm ▸ grantA.1) lease grantB
  let stop:=run retire (phaseSpliceOldCfg 2 c) (m+3)
  have measured : TexOriginalMeasuredWriteBank retire (phaseSpliceOldCfg 2 c) (m+3) stop ownsA ownsB :=
    ⟨by rw [rMode]; exact rEarly,rfl,rVisit⟩
  let x:=phaseSpliceView (0:Fin 2) stop
  obtain ⟨fMeasured,fMode,fA,fB,fTape,fFlag,fOld,fOff⟩:=
    texOriginalActualPostShiftFlagPaid emitted x rfl Aj (rA.trans atA) ownsA ownsB writesA grantA (rVisit _ le_rfl).2
  let out:=run flag x 1
  have joined:=texOriginalMeasuredWriteBankAppend retire flag (phaseSpliceOldCfg 2 c) stop (0:Fin 2) out (m+3) 1 (by decide) ownsA ownsB measured fMeasured
  rw [rMode] at joined
  have pose:y=phaseSpliceNewCfg 4 out:=joined.atStop
  have outB : out.tapeB=x.tapeB := fTape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pose]
    exact joined
  · rw [pose]; exact congrArg (phaseSpliceNewMode 4) fMode
  · rw [pose]; exact fA
  · rw [pose]; exact fB.trans rB
  · rw [pose]
    change texEpochRecordLeftRead hg (out.tapeB S)=false
    rw [outB]
    exact rClear
  · rw [pose]; exact fFlag
  · intro z; rw [pose]; exact (fOld z).trans (congrArg (stationarySlotOld (by decide : 0<2)) (congrFun rTape z))
  · intro z ne; rw [pose]; exact (fOff z ne).trans (congrFun rTape z)
  · intro z ne
    rw [pose]
    change out.tapeB z=c.tapeB z
    rw [outB]
    exact rOff z ne
  · intro z j
    rw [pose]
    change texEpochLaneGuideRead D hg (out.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j
    rw [outB]
    exact rGuide z j
  · intro z
    rw [pose]
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)
    rw [outB]
    exact rRaw z

end TwoTapes.Physical.Preparation
