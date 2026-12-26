module
public import WindowTexOriginalDirectActualAFieldOrder
public import WindowTexActualSelectedAllocatorNavA
public import WindowTexFixedArithBReserve
public import WindowTexOriginalSharedFrameCarrierMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The chosen selected A/B carriers and the actual staging carriers
are literal equal cardinal expressions when the same record factor
p is selected. This does not identify an unavailable old factory. -/
theorem texActualSelectedFirstStageCarrierShape (p a b : Nat) :
    2*TexSelectedAllocatorFullA p a=
      2*TexOriginalDirectDonorA p (ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) ∧
    TexFixedArithFullB p b=TexOriginalSharedFrameB p (TexFixedArithRaw b) := by
  exact ⟨rfl,rfl⟩

/-- The physically permuted old staging view retains precisely the
original header word before it is decoded as raw A. This primitive
field-order equality is proved before introducing packed addresses. -/
theorem texActualSelectedFirstStageHeaderWord {p h : Nat} (hp : 0<p)
    (w : Fin (2*(2*(p*h)))) :
    stationarySlotOld (by decide : 0<2)
      (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp w))=
      stationaryTaggedSlotOld hp (stationarySlotOld (by decide : 0<2) w) := by
  let b:=stationarySlotOld (by decide : 0<2) w
  let c:=stationarySlotOld (by decide : 0<2) b
  let old:=stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (stationarySlotWord (stationarySlotPayload hp c)
      (stationarySlotWord (stationarySlotPayload (by decide : 0<2) b) (stationarySlotOld hp c)))
  have moved : texOriginalDirectOldAFieldOrder hp w=old := rfl
  rw [moved]
  dsimp [old,stationaryTaggedSlotOld]
  simp only [stationarySlotOld_word]
  change stationarySlotOld hp c=stationarySlotOld hp c
  rfl

end TwoTapes.Physical.Preparation
