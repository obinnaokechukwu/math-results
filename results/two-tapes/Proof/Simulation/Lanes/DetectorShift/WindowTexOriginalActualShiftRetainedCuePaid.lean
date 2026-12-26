module
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual temporary retained-start cue on selected guide plane,
not an actual logical mark. After all fits passed the selected W
comparison guide is cleared; outgoing capture physically reaches
W+a. One real row stamps that very address. After the cap author
returns, the same guide is actually sought and erased.
The sign reserve and temporary saved-left are separate fields. -/
def texOriginalActualShiftRetainedCueRows {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (value : Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then ⟨1,x,texEpochLaneGuidePut D hg y lane.castSucc value,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualShiftRetainedCuePaid {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) (value : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ownsA ownsB writesB : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let T := texOriginalActualShiftRetainedCueRows D hg lane value
    let R := run T c
    let y := R 1
    y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (y.tapeB c.headB) lane.castSucc=value ∧
    (∀ z,z≠c.headB→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ writesB c.headB := by
  intro T R y
  let w := c.tapeB c.headB
  let v := texEpochLaneGuidePut D hg w lane.castSucc value
  have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext z
    by_cases eq : z=c.headA <;> simp [overwrite,eq]
  have endExact : y=⟨1,c.tapeA,overwrite c.tapeB c.headB v,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texOriginalActualShiftRetainedCueRows]
    rw [entry,ite_eq_left rfl,echo]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have fields := texEpochLaneGuidePutFields D hg w lane.castSucc value
  have here : y.tapeB c.headB=v := by rw [endExact]; simp [overwrite]
  have outside (z : Int) (hz : z≠c.headB) : y.tapeB z=c.tapeB z := by rw [endExact]; simp [overwrite,hz]
  refine ⟨?_,?_,?_,?_,?_,outside,?_,?_,?_,?_,grant⟩
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [here]; exact fields.1
  · intro z j hj
    by_cases eq : z=c.headB
    · rw [eq,here]; exact fields.2.1 j hj
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,here]; exact fields.2.2.1
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,here]; exact fields.2.2.2
    · rw [outside z eq]
  · intro t ht
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · exact ⟨oa,ob⟩
    · rw [show R 1=y from rfl,endExact]
      exact ⟨oa,ob⟩

theorem texOriginalActualShiftRetainedCueUnique {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (hi : Int) (_span : c.headB≤hi)
    (clear : ∀ z,c.headB≤z→z≤hi→texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=false)
    (ownsA ownsB writesB : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let y := run (texOriginalActualShiftRetainedCueRows D hg lane true) c 1
    ∀ z,c.headB≤z→z≤hi→texEpochLaneGuideRead D hg (y.tapeB z) lane.castSucc=decide (z=c.headB) := by
  intro y z loZ hiZ
  obtain ⟨_,_,_,_,here,outside,_,_,_,_,_⟩ :=
    texOriginalActualShiftRetainedCuePaid D hg lane true c entry ownsA ownsB writesB oa ob grant
  by_cases eq : z=c.headB
  · rw [eq,here]; exact (decide_eq_true_eq.mpr rfl).symm
  · rw [outside z eq,clear z loZ hiZ,decide_eq_false eq]

end TwoTapes.Physical.Preparation
