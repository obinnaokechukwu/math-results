module
public import WindowTexRefinedActualBpGuidePutSharedBody
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Clear the original dedicated Bp bit in the already-written
inner raw word of one actual guided placement row. The existing
outer stationary/W guides are retained in that very physical word,
and no state or head action is changed. -/
def texRefinedActualBpClearGuidedRow {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (T : Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b) := fun q x y=>
  let row := T q x y
  let w := stationarySlotOld (texEpochRecordGuidePos hg) row.writeB
  let tag := stationarySlotPayload (texEpochRecordGuidePos hg) row.writeB
  ⟨row.state,row.writeA,stationarySlotWord tag
    (texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret w 0),row.moveA,row.moveB⟩

/-- A visited actual scanned B address has its old dedicated guide
cleared. This is induction on the real paid writes, not inference
from a distant ending head. Outer guide data is not affected by
this additional physical field update. -/
theorem texRefinedActualBpClearGuidedVisited {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (T : Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (c : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let actual := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret T
    let R := run actual c
    let read := fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      stationarySlotPayload (by decide : 0<2)
        (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret
          (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    ∀ t z,(∃ i<t,(R i).headB=z) → read ((R t).tapeB z)=0 := by
  intro actual R read t
  induction t with
  | zero =>
    intro z seen
    obtain ⟨i,hi,_⟩ := seen
    exact (Nat.not_lt_zero i hi).elim
  | succ t ih =>
    intro z seen
    let x := R t
    let row := T x.state (x.tapeA x.headA) (x.tapeB x.headB)
    let inner := stationarySlotOld (texEpochRecordGuidePos hg) row.writeB
    let tag := stationarySlotPayload (texEpochRecordGuidePos hg) row.writeB
    let ink := stationarySlotWord tag (texRefinedActualBpGuidePut h0 hc hb hp hB hbody hret inner 0)
    change read (overwrite x.tapeB x.headB ink z)=0
    by_cases atHead : z=x.headB
    · rw [atHead,overwrite,ite_eq_left rfl]
      unfold read ink
      rw [stationarySlotOld_word]
      exact (texRefinedActualBpGuidePutFields h0 hc hb hp hB hbody hret inner 0).1
    · rw [overwrite,ite_eq_right atHead]
      apply ih z
      obtain ⟨i,hi,eq⟩ := seen
      have early : i<t := by
        by_contra no
        have same : i=t := by omega
        subst i
        exact atHead eq.symm
      exact ⟨i,early,eq⟩


end TwoTapes.Physical.Preparation
