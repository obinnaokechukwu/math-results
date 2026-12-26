module
public import WindowTexActualEpochClearSelectedStationaryGuide
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- One actual paid row marks a selected stationary trailing edge.
Only its existing independent writeback flag is modified; the
logical tape data and true head mark are in the protected original
raw word. Other selected lanes, record-left, and the fixed
nonlogical high guide are held. -/
def texEpochMarkStationaryTrailingTable {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>
    if q=0 then ⟨1,x,texEpochLaneGuidePut D hg y lane.castSucc true,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Actual trailing writeback author after the independent whole
stationary clear and true signed three-short stroke positioning.
The earlier measured physical state supplies the exact target;
there is no teleportation in this one-row author. -/
theorem texEpochActuallyMarksStationaryTrailing {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (S target : Int) (L : Nat) (atTarget : c.headB=target)
    (inside : ∃ i≤4*L,target=S+Int.ofNat i)
    (clear : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (S+Int.ofNat i)) lane.castSucc=false)
    (ownsA ownsB writesB : Int→Prop) (aRead : ownsA c.headA) (bRead : ownsB target) (write : writesB target) :
    let T:=texEpochMarkStationaryTrailingTable (a:=a) (b:=b) D hg lane
    let y:=run T c 1
    y.state=1 ∧ y.headA=c.headA ∧ y.headB=target ∧ y.tapeA=c.tapeA ∧
    (∀ t≤1,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
    (∀ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (S+Int.ofNat i)) lane.castSucc=decide (S+Int.ofNat i=target)) ∧
    (∃ i≤4*L,texEpochLaneGuideRead D hg (y.tapeB (S+Int.ofNat i)) lane.castSucc=true) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠lane.castSucc → texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,¬writesB z → y.tapeB z=c.tapeB z) := by
  intro T y
  let new:=texEpochLaneGuidePut D hg (c.tapeB target) lane.castSucc true
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have endPose : y=⟨1,c.tapeA,overwrite c.tapeB target new,c.headA,target⟩ := by
    change step T c=_
    unfold step T texEpochMarkStationaryTrailingTable
    rw [entry,ite_eq_left rfl]
    dsimp only
    rw [echo,atTarget]
    simp [new,Motion.delta]
  have fields:=texEpochLaneGuidePutFields D hg (c.tapeB target) lane.castSucc true
  have here : y.tapeB target=new := by
    rw [endPose]
    simp [overwrite]
  have outside (z : Int) (ne : z≠target) : y.tapeB z=c.tapeB z := by
    rw [endPose]
    simp [overwrite,ne]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endPose]
  · rw [endPose]
  · rw [endPose]
  · rw [endPose]
  · intro t ht
    have z : t=0 ∨ t=1 := by omega
    rcases z with h|h
    · subst t
      exact ⟨aRead,by change ownsB c.headB; rw [atTarget]; exact bRead⟩
    · subst t
      change ownsA y.headA ∧ ownsB y.headB
      rw [endPose]
      exact ⟨aRead,bRead⟩
  · intro i hi
    by_cases same : S+Int.ofNat i=target
    · rw [same,here]
      exact fields.1.trans (decide_eq_true rfl).symm
    · rw [outside _ same,decide_eq_false same]
      exact clear i hi
  · obtain ⟨i,hi,eq⟩:=inside
    refine ⟨i,hi,?_⟩
    rw [←eq,here]
    exact fields.1
  · intro z
    by_cases same : z=target
    · rw [same,here]
      exact ⟨fields.2.2.2,fields.2.2.1,fields.2.1⟩
    · rw [outside _ same]
      exact ⟨rfl,rfl,fun _ _=>rfl⟩
  · intro z no
    exact outside z (fun eq=>no (eq.symm ▸ write))

end TwoTapes.Physical.Preparation
