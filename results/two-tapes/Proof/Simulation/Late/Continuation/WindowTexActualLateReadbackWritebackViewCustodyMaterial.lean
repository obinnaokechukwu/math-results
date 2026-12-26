module
public import WindowTexOriginalLateDirectWritebackPhysicalAView
public import WindowTexOriginalActualCarrierLateDirectReadback

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The two real physical field-order views agree on endpoint,
payload and the pair of immutable tag plus raw header fields. -/
theorem texActualLateReadbackWritebackViewsMaterial {p h:Nat} (hp:0<p) (w:Fin (2*TexOriginalDirectDonorA p h)) :
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let raw:=texOriginalDirectEndpointOld (AV w)
    stationaryTaggedSlotOld hp (V w)=stationarySlotWord (stationaryTaggedSlotLast raw) (stationaryTaggedSlotOld hp raw) ∧
    stationaryTaggedSlotData hp (V w)=stationaryTaggedSlotData hp raw := by
  intro AV V raw
  let a:=stationarySlotOld (by decide : 0<2) w
  let b:=stationarySlotOld (by decide : 0<2) a
  let c:=stationarySlotOld (by decide : 0<2) b
  have rawEq : raw=stationarySlotWord (stationarySlotPayload (by decide : 0<2) a)
    (stationarySlotWord (stationarySlotPayload hp c)
      (stationarySlotWord (stationarySlotPayload (by decide : 0<2) b) (stationarySlotOld hp c))) := by
    have image : AV w=stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
      (stationarySlotWord (stationarySlotPayload (by decide : 0<2) a)
        (stationarySlotWord (stationarySlotPayload hp c)
          (stationarySlotWord (stationarySlotPayload (by decide : 0<2) b) (stationarySlotOld hp c)))) := rfl
    change texOriginalDirectEndpointOld (AV w)=_
    rw [image]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have fields:=texOriginalLateDirectWritebackAViewFields hp w
  rw [rawEq]
  simp only [stationaryTaggedSlotLast,stationaryTaggedSlotOld,stationaryTaggedSlotData,
    stationarySlotOld_word,stationarySlotPayload_word]
  exact ⟨fields.2.2,fields.2.1⟩

/-- One actual readback letter changes only the selected record
payload. Its external endpoint, both old tag bits and full raw
header are unchanged; the new writeback view reads the actual
returned record datum, not an assumed value. -/
theorem texActualLateReadbackWordCustodyMaterial {p h:Nat} (hp:0<p) (w:Fin (2*TexOriginalDirectDonorA p h))
    (datum:Fin p) :
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let x:=AV w
    let raw:=texOriginalDirectEndpointOld x
    let stage:=stationarySlotWord (texOriginalDirectEndpointBit x)
      (stationaryTaggedSlotPut hp raw datum (stationaryTaggedSlotLast raw))
    let y:=AV.symm stage
    stationaryTaggedSlotOld hp (V y)=stationaryTaggedSlotOld hp (V w) ∧
    stationaryTaggedSlotData hp (V y)=datum ∧
    stationarySlotPayload (by decide : 0<2) y=stationarySlotPayload (by decide : 0<2) w := by
  intro AV V x raw stage y
  have image:AV y=stage := AV.apply_symm_apply _
  have inner:texOriginalDirectEndpointOld (AV y)=stationaryTaggedSlotPut hp raw datum (stationaryTaggedSlotLast raw) := by
    rw [image]
    unfold stage
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have now:=texActualLateReadbackWritebackViewsMaterial hp y
  have prior:=texActualLateReadbackWritebackViewsMaterial hp w
  have nOld : stationaryTaggedSlotOld hp (V y)=stationarySlotWord
    (stationaryTaggedSlotLast (texOriginalDirectEndpointOld (AV y)))
    (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (AV y))) := now.1
  have pOld : stationaryTaggedSlotOld hp (V w)=stationarySlotWord
    (stationaryTaggedSlotLast raw) (stationaryTaggedSlotOld hp raw) := prior.1
  have nData : stationaryTaggedSlotData hp (V y)=stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (AV y)) := now.2
  refine ⟨?_,?_,?_⟩
  · rw [nOld,pOld,inner]
    simp only [stationaryTaggedSlotPut,stationaryTaggedSlotLast,stationaryTaggedSlotOld,
      stationarySlotOld_word,stationarySlotPayload_word]
  · rw [nData,inner]
    simp only [stationaryTaggedSlotPut,stationaryTaggedSlotData,stationarySlotOld_word,stationarySlotPayload_word]
  · rw [←texOriginalDirectActualAFieldOrderEndpoint hp y,←texOriginalDirectActualAFieldOrderEndpoint hp w]
    change texOriginalDirectEndpointBit (AV y)=texOriginalDirectEndpointBit x
    rw [image]
    unfold stage
    exact stationarySlotPayload_word (by decide : 0<2) _ _

end TwoTapes.Physical.Preparation
