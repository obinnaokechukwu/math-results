module
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowTexOriginalSharedRecordPut

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed retained lane physical row: source A endpoint controls stop,
while destination B endpoint remains whatever distinct field was
already authored there. Destination guide/headers/opcode remain intact.
The copied mark is retained at its actual stationary address. -/
def texOriginalSharedRetainedWriteTable {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (i : Fin k) (motionB : Motion) :
    Table 2 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
  fun q x y => if q=0 then
    let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
    let src := E (stationaryTaggedSlotData hp x) i
    let dst := texOriginalWriteRetainedTrack E i src (stationaryTaggedSlotData hp body)
    let out := texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast body)
    if stationaryTaggedSlotLast x=1 then ⟨1,x,out,.stay,.stay⟩ else ⟨0,x,out,.right,motionB⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalSharedRetainedWriteActualRow {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (i : Fin k) (motionB : Motion)
    (x : Fin (2*(p*h))) (y : Fin (TexOriginalSharedFrameB p b)) :
    let row := texOriginalSharedRetainedWriteTable hp hd hh hr E i motionB (0 : Fin 2) x y
    let src := E (stationaryTaggedSlotData hp x) i
    let body := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr y))
    let z := row.writeB
    let out := unitRulerOld hd (unitRulerOld hh (unitRulerOld hr z))
    row.writeA=x ∧
    (∀ j,E (stationaryTaggedSlotData hp out) j=
      (if j=i then src else E (stationaryTaggedSlotData hp body) j)) ∧
    stationaryTaggedSlotLast out=stationaryTaggedSlotLast body ∧
    stationaryTaggedSlotOld hp out=stationaryTaggedSlotOld hp body ∧
    unitRulerBits z=unitRulerBits y ∧
    unitRulerBits (unitRulerOld hr z)=unitRulerBits (unitRulerOld hr y) ∧
    unitRulerBits (unitRulerOld hh (unitRulerOld hr z))=unitRulerBits (unitRulerOld hh (unitRulerOld hr y)) := by
  intro row src body z out
  let dst := texOriginalWriteRetainedTrack E i src (stationaryTaggedSlotData hp body)
  let next := texOriginalSharedRecordPut hp hd hh hr y dst (stationaryTaggedSlotLast body)
  have rowA : row.writeA=x := by
    by_cases last : stationaryTaggedSlotLast x=1
    · simp [row,texOriginalSharedRetainedWriteTable,last]
    · simp [row,texOriginalSharedRetainedWriteTable,last]
  have rowB : z=next := by
    by_cases last : stationaryTaggedSlotLast x=1
    · simp [z,row,next,dst,src,body,texOriginalSharedRetainedWriteTable,last]
    · simp [z,row,next,dst,src,body,texOriginalSharedRetainedWriteTable,last]
  obtain ⟨raw,op,h₂,h₁⟩ := texOriginalSharedRecordPutFields hp hd hh hr y dst (stationaryTaggedSlotLast body)
  have reached : out=stationaryTaggedSlotPut hp body dst (stationaryTaggedSlotLast body) := by
    change unitRulerOld hd (unitRulerOld hh (unitRulerOld hr z))=_
    rw [rowB]
    exact raw
  obtain ⟨protectedOld,record,endpoint⟩ := stationaryTaggedSlotPutFields hp body dst (stationaryTaggedSlotLast body)
  refine ⟨rowA,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [reached,record]
    exact texOriginalWriteRetainedTrackFields E i j src (stationaryTaggedSlotData hp body)
  · rw [reached]
    exact endpoint
  · rw [reached]
    exact protectedOld
  · rw [rowB]
    exact op
  · rw [rowB]
    exact h₂
  · rw [rowB]
    exact h₁

end TwoTapes.Physical.Preparation
