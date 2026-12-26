module
public import WindowTexActualFirstReturnShortCapPutMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read-only packed custody of every selected A field except the
existing short low/high bits being reauthored. No additional
physical alphabet layer is introduced. -/
def texActualFirstReturnShortCapProtectedMaterial {p a : Nat}
    (hp : 0<p) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) :
    Fin (2*(2*(2*(p*(4*(4*(4*(UnitRulerB (ConsumedPackedB a))))))))) :=
  let old:=stationarySlotOld (by decide : 0<2) w
  let O:=texSelectedAllocatorAOuter hA hp old
  stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (stationarySlotWord O.1 (stationarySlotWord O.2.1 (stationarySlotWord O.2.2.1
      (stationarySlotWord O.2.2.2.1 (stationarySlotWord O.2.2.2.2
        (stationarySlotWord (unitRulerBits (texPreparedChildRawA hA hp old))
          (unitRulerOld hw (texFixedSecondARead ha hA hp old))))))))

theorem texActualFirstReturnShortCapProtectedPutMaterial {p a : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (w : Fin (2*TexSelectedAllocatorFullA p a)) (lo hi : Bool) :
    texActualFirstReturnShortCapProtectedMaterial hp hw ha hA (texActualFirstReturnShortCapPutMaterial hp hw ha hA w lo hi)=
      texActualFirstReturnShortCapProtectedMaterial hp hw ha hA w := by
  obtain ⟨_low,_high,_nav,_deep,outer,long,body,external⟩:=
    texActualFirstReturnShortCapPutFieldsMaterial hp ha0 hN hw ha hA w lo hi
  unfold texActualFirstReturnShortCapProtectedMaterial
  dsimp only
  rw [external,outer,long,body]

private theorem texActualShortCapPartsMaterial {p h : Nat} (hp : 0<p)
    {x y : Fin p} {u v : Fin h} (equal : stationarySlotWord x u=stationarySlotWord y v) :
    x=y ∧ u=v := by
  have a:=congrArg (stationarySlotPayload hp) equal
  have b:=congrArg (stationarySlotOld hp) equal
  rw [stationarySlotPayload_word,stationarySlotPayload_word] at a
  rw [stationarySlotOld_word,stationarySlotOld_word] at b
  exact ⟨a,b⟩

/-- The packed protected observation really preserves the external
endpoint, original selected A datum/header, long and entire nested
width/Nav/deep word. This is the exact field projection needed
downstream, not an implication from a numeric count. -/
theorem texActualFirstReturnShortCapProtectedFieldsMaterial {p a : Nat}
    (hp : 0<p) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (x y : Fin (2*TexSelectedAllocatorFullA p a))
    (held : texActualFirstReturnShortCapProtectedMaterial hp hw ha hA x=
      texActualFirstReturnShortCapProtectedMaterial hp hw ha hA y) :
    stationarySlotPayload (by decide : 0<2) x=stationarySlotPayload (by decide : 0<2) y ∧
    texSelectedAllocatorAOuter hA hp (stationarySlotOld (by decide : 0<2) x)=
      texSelectedAllocatorAOuter hA hp (stationarySlotOld (by decide : 0<2) y) ∧
    unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x))=
      unitRulerBits (texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)) ∧
    texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) x)=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) y) := by
  unfold texActualFirstReturnShortCapProtectedMaterial at held
  dsimp only at held
  obtain ⟨o0,t0⟩:=texActualShortCapPartsMaterial (by decide : 0<2) held
  obtain ⟨o1,t1⟩:=texActualShortCapPartsMaterial (by decide : 0<2) t0
  obtain ⟨o2,t2⟩:=texActualShortCapPartsMaterial (by decide : 0<2) t1
  obtain ⟨o3,t3⟩:=texActualShortCapPartsMaterial hp t2
  obtain ⟨o4,t4⟩:=texActualShortCapPartsMaterial (by decide : 0<4) t3
  obtain ⟨o5,t5⟩:=texActualShortCapPartsMaterial (by decide : 0<4) t4
  obtain ⟨long,body⟩:=texActualShortCapPartsMaterial (by decide : 0<4) t5
  exact ⟨o0,Prod.ext o1 (Prod.ext o2 (Prod.ext o3 (Prod.ext o4 o5))),long,congrArg (unitRulerOld hN) body⟩

end TwoTapes.Physical.Preparation
