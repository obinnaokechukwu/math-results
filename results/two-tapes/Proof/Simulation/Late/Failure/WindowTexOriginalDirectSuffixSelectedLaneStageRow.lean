module
public import WindowTexOriginalWindowCopybackActualLaneFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Direct next-child staging uses the actual current stationary
radius of one lane. Its source B is not a full packed word donor:
different lanes may have different physical source-left coordinates.
The destination slot's exact last guide decides termination. -/
def texOriginalDirectSuffixSelectedLaneStageTable {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k) :
    Table 2 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
  fun q x y => if q=0 then
    let picked := texSharedWindowLaneWord hp hd hh hr E y lane
    let dst := texOriginalWriteRetainedTrack E lane picked (stationaryTaggedSlotData hp x)
    let a := stationaryTaggedSlotPut hp x dst (stationaryTaggedSlotLast x)
    if stationaryTaggedSlotLast x=1 then ⟨1,a,y,.stay,.stay⟩
    else ⟨0,a,y,.right,.right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalDirectSuffixSelectedLaneStageRow {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (lane : Fin k)
    (x : Fin (2*(p*h))) (y : Fin (TexOriginalSharedFrameB p b)) :
    let row := texOriginalDirectSuffixSelectedLaneStageTable hp hd hh hr E lane (0 : Fin 2) x y
    row.writeB=y ∧
    stationaryTaggedSlotOld hp row.writeA=stationaryTaggedSlotOld hp x ∧
    stationaryTaggedSlotLast row.writeA=stationaryTaggedSlotLast x ∧
    (∀ j,E (stationaryTaggedSlotData hp row.writeA) j=
      if j=lane then texSharedWindowLaneWord hp hd hh hr E y lane else E (stationaryTaggedSlotData hp x) j) := by
  intro row
  let inWord := texSharedWindowLaneWord hp hd hh hr E y lane
  let v := texOriginalWriteRetainedTrack E lane inWord (stationaryTaggedSlotData hp x)
  let w := stationaryTaggedSlotPut hp x v (stationaryTaggedSlotLast x)
  have a : row.writeA=w := by
    by_cases stop : stationaryTaggedSlotLast x=1 <;>
      simp [row,w,v,inWord,texOriginalDirectSuffixSelectedLaneStageTable,stop]
  have b : row.writeB=y := by
    by_cases stop : stationaryTaggedSlotLast x=1 <;>
      simp [row,texOriginalDirectSuffixSelectedLaneStageTable,stop]
  have fields := stationaryTaggedSlotPutFields hp x v (stationaryTaggedSlotLast x)
  refine ⟨b,(congrArg (stationaryTaggedSlotOld hp) a).trans fields.1,
    (congrArg stationaryTaggedSlotLast a).trans fields.2.2,?_⟩
  intro j
  rw [a,fields.2.1]
  exact texOriginalWriteRetainedTrackFields E lane j inWord (stationaryTaggedSlotData hp x)

end TwoTapes.Physical.Preparation
