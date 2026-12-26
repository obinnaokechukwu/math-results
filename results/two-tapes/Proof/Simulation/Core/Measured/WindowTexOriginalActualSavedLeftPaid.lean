module
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Temporary saved-strip left marker on its real physically
reached inlet. This component is already in the fixed alphabet.
It is separate from logical guides/signs and original data. Only
the local saved-strip seek sees it; remove before any other
recordLeft scan traverses this corridor. -/
def texOriginalActualSavedLeftRows {a b r : Nat} (hg : 0<r) (value : Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then ⟨1,x,texEpochRecordLeftPut hg y value,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualSavedLeftPaid {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (value : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (atSaved : c.headB=W+Int.ofNat (7*m+1))
    (ownsA ownsB writesB : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let T := texOriginalActualSavedLeftRows hg value
    let R := run T c
    let y := R 1
    y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    texEpochRecordLeftRead hg (y.tapeB (W+Int.ofNat (7*m+1)))=value ∧
    (∀ z,z≠W+Int.ofNat (7*m+1)→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ writesB (W+Int.ofNat (7*m+1)) := by
  intro T R y
  let v := texEpochRecordLeftPut hg (c.tapeB c.headB) value
  have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext z
    by_cases eq : z=c.headA <;> simp [overwrite,eq]
  have endExact : y=⟨1,c.tapeA,overwrite c.tapeB c.headB v,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texOriginalActualSavedLeftRows]
    rw [entry,ite_eq_left rfl,echo]
    simp only [Motion.delta,Int.add_zero,v]
  have fields := texEpochRecordLeftPutFields hg (c.tapeB c.headB) value
  have here : y.tapeB c.headB=v := by rw [endExact]; simp [overwrite]
  have outside (z : Int) (hz : z≠c.headB) : y.tapeB z=c.tapeB z := by rw [endExact]; simp [overwrite,hz]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,atSaved ▸ grant⟩
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [←atSaved,here]; exact fields.1
  · intro z hz
    exact outside z (by rw [atSaved]; exact hz)
  · intro z j
    by_cases eq : z=c.headB
    · rw [eq,here]
      exact (texEpochRecordLeftPutLaneGuideOldView D hg (c.tapeB c.headB) value).2.1 j
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,here]; exact fields.2.2
    · rw [outside z eq]
  · intro t ht
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · exact ⟨oa,ob⟩
    · change ownsA y.headA ∧ ownsB y.headB
      rw [endExact]; exact ⟨oa,ob⟩

end TwoTapes.Physical.Preparation
