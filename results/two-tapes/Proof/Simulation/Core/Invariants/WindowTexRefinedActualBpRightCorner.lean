module
public import WindowTexRefinedActualFullBpPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual Bc−1 corner must be physically scanned. Its
selected original Bp guide is set in one paid stationary-A
leftward B row. The next cell is Bc−2, not a free rebase. -/
def texRefinedActualBpRightCornerTable {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    Table 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) := fun q x y=>
  if q=0 then ⟨1,x,texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret y 1,.stay,.left⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texRefinedActualBpRightCornerMeasured {a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Bc : Int) (entry : c.state=0) (atCorner : c.headB=Bc-1)
    (ownsA ownsB writeGuide : Int→Prop)
    (home : ownsA c.headA) (source : ownsB (Bc-1) ∧ writeGuide (Bc-1))
    (target : ownsB (Bc-2)) :
    let T := texRefinedActualBpRightCornerTable hg h0 hc hb hp hB hbody hret
    let y := run T c 1
    y.state=1 ∧ y.headA=c.headA ∧ y.headB=Bc-2 ∧ y.tapeA=c.tapeA ∧
    texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret (y.tapeB (Bc-1))=1 ∧
    (∀ z,z≠Bc-1→y.tapeB z=c.tapeB z) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (ownsA c.headA ∧ ownsB c.headB ∧ writeGuide c.headB ∧ ownsA y.headA ∧ ownsB y.headB) := by
  intro T y
  let ink := texRefinedActualFullBpPut hg h0 hc hb hp hB hbody hret (c.tapeB (Bc-1)) 1
  have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
      ⟨1,c.tapeA c.headA,ink,.stay,.left⟩ := by
    rw [entry,atCorner]
    rfl
  have hold : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext z
    by_cases eq : z=c.headA <;> simp [overwrite,eq]
  have actual : y=⟨1,c.tapeA,overwrite c.tapeB (Bc-1) ink,c.headA,Bc-2⟩ := by
    change step T c=_
    unfold step
    rw [row]
    dsimp only
    have move : c.headB+(-1)=Bc-2 := by rw [atCorner]; omega
    rw [hold]
    change (⟨1,c.tapeA,overwrite c.tapeB c.headB ink,c.headA+0,c.headB+(-1)⟩ :
      Configuration 2 a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) = _
    rw [Int.add_zero,move,atCorner]
  rw [actual]
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,home,?_,?_,home,target⟩
  · change texRefinedActualFullBpRead hg h0 hc hb hp hB hbody hret
      (overwrite c.tapeB (Bc-1) ink (Bc-1))=1
    rw [overwrite,ite_eq_left rfl]
    exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret _ _).1
  · intro z off
    change overwrite c.tapeB (Bc-1) ink z=c.tapeB z
    rw [overwrite,ite_eq_right off]
  · intro z
    change stationarySlotPayload (texEpochRecordGuidePos hg) (overwrite c.tapeB (Bc-1) ink z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)
    by_cases atHead : z=Bc-1
    · rw [atHead,overwrite,ite_eq_left rfl]
      exact (texRefinedActualFullBpPutFields hg h0 hc hb hp hB hbody hret _ _).2.1
    · rw [overwrite,ite_eq_right atHead]
  · rw [atCorner]; exact source.1
  · rw [atCorner]; exact source.2

end TwoTapes.Physical.Preparation
