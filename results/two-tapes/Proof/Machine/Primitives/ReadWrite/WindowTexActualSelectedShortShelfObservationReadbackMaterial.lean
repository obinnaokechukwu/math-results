module
public import WindowTexActualSelectedShortShelfStaticObserversMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Equality of the actual packed shelf observer gives each of
the three physical flags, not an equality inferred from a decoder. -/
theorem texActualSelectedShortShelfObservationReadbackMaterial {p b : Nat}
    (hb : 0<ConsumedPackedB b) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (w z : Fin (TexFixedSecondFullB p b))
    (held : texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret w=
      texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret z) :
    let shelf:=texFixedSecondFirstShortShelf hb hp hB hbody hret
    unaryShortShelfActive hb (shelf w)=unaryShortShelfActive hb (shelf z) ∧
    unaryShortShelfFirst (shelf w)=unaryShortShelfFirst (shelf z) ∧
    unaryShortShelfLast (shelf w)=unaryShortShelfLast (shelf z) := by
  intro shelf
  have held' : stationarySlotWord (rulerTwoBits (unaryShortShelfActive hb (shelf w)) false)
      (rulerTwoBits (unaryShortShelfFirst (shelf w)) (unaryShortShelfLast (shelf w))) =
    stationarySlotWord (rulerTwoBits (unaryShortShelfActive hb (shelf z)) false)
      (rulerTwoBits (unaryShortShelfFirst (shelf z)) (unaryShortShelfLast (shelf z))) := held
  have live:=congrArg (stationarySlotPayload (by decide : 0<4)) held'
  have pair:=congrArg (stationarySlotOld (by decide : 0<4)) held'
  rw [stationarySlotPayload_word,stationarySlotPayload_word] at live
  rw [stationarySlotOld_word,stationarySlotOld_word] at pair
  obtain ⟨lw,_⟩:=rulerTwoBitsRead (unaryShortShelfActive hb (shelf w)) false
  obtain ⟨lz,_⟩:=rulerTwoBitsRead (unaryShortShelfActive hb (shelf z)) false
  obtain ⟨fw,ew⟩:=rulerTwoBitsRead (unaryShortShelfFirst (shelf w)) (unaryShortShelfLast (shelf w))
  obtain ⟨fz,ez⟩:=rulerTwoBitsRead (unaryShortShelfFirst (shelf z)) (unaryShortShelfLast (shelf z))
  exact ⟨lw.symm.trans ((congrArg rulerLowBit live).trans lz),
    fw.symm.trans ((congrArg rulerLowBit pair).trans fz),
    ew.symm.trans ((congrArg rulerHighBit pair).trans ez)⟩

end TwoTapes.Physical.Preparation
