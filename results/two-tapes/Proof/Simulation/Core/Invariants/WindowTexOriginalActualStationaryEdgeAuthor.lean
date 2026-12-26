module
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual remaining edge author, at the B head reached by the
signed emitted writer, not an arithmetic repositioning. The chosen
nonlogical guide digit is reused only in this local stationary
record; this operation does not move either physical head. -/
def texOriginalActualStationaryEdgeTable {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hr : 0<r) (value : Bool) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then
    ⟨1,x,texEpochLaneGuidePut D hr y (Fin.last k) value,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualStationaryEdgeOnePaid {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hr : 0<r) (value : Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ownsA ownsB writesB : Int → Prop)
    (oa : ownsA c.headA) (ob : ownsB c.headB) (_grant : writesB c.headB) :
    let T := texOriginalActualStationaryEdgeTable D hr value
    let R := run T c
    let y := R 1
    y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hr (y.tapeB c.headB) (Fin.last k)=value ∧
    (∀ z,z≠c.headB → y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠Fin.last k → texEpochLaneGuideRead D hr (y.tapeB z) j=texEpochLaneGuideRead D hr (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hr (y.tapeB z)=texEpochRecordLeftRead hr (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R y
  let w := c.tapeB c.headB
  let v := texEpochLaneGuidePut D hr w (Fin.last k) value
  have stepExact : y=⟨1,c.tapeA,overwrite c.tapeB c.headB v,c.headA,c.headB⟩ := by
    change step T c=_
    have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
      funext i
      by_cases eq : i=c.headA <;> simp [overwrite,eq]
    unfold step
    dsimp only [T,texOriginalActualStationaryEdgeTable]
    rw [entry,ite_eq_left rfl,echo]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have fields := texEpochLaneGuidePutFields D hr w (Fin.last k) value
  have here : y.tapeB c.headB=v := by rw [stepExact]; simp [overwrite]
  have outside (z : Int) (hz : z≠c.headB) : y.tapeB z=c.tapeB z := by rw [stepExact]; simp [overwrite,hz]
  refine ⟨?_,?_,?_,?_,?_,outside,?_,?_,?_,?_⟩
  · rw [stepExact]
  · rw [stepExact]
  · rw [stepExact]
  · rw [stepExact]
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
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
    · exact ⟨oa,ob⟩
    · rw [show R 1=y from rfl,stepExact]
      exact ⟨oa,ob⟩

/-- The unique edge is a consequence of the real paid author and
the actually cleared old stationary interval. The physical B head
may coincide with its first cell (empty emission), and this still
writes a true unique edge. No default-zero provenance. -/
theorem texOriginalActualStationaryEdgeUnique {a b r k : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hr : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (lo hi : Int) (_inside : lo≤c.headB ∧ c.headB≤hi)
    (cleared : ∀ z,lo≤z → z≤hi → texEpochLaneGuideRead D hr (c.tapeB z) (Fin.last k)=false)
    (ownsA ownsB writesB : Int → Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let y := run (texOriginalActualStationaryEdgeTable D hr true) c 1
    ∀ z,lo≤z → z≤hi → texEpochLaneGuideRead D hr (y.tapeB z) (Fin.last k)=decide (z=c.headB) := by
  intro y z hz hhi
  obtain ⟨_,_,_,_,here,outside,_,_,_,_⟩ := texOriginalActualStationaryEdgeOnePaid D hr true c entry ownsA ownsB writesB oa ob grant
  by_cases atEdge : z=c.headB
  · rw [atEdge,here]
    simp
  · rw [outside z atEdge,cleared z hz hhi,decide_eq_false atEdge]

end TwoTapes.Physical.Preparation
