module
public import WindowTexOriginalLateDirectWritebackPhysicalAView
public import WindowTexOriginalDirectActualAFieldOrder

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Clear the real selected payload and physical endpoint on the
once-chosen A word, retaining both allocator tag digits and the full
deep raw A word. The independently allocated old slot selectors are
not confused with the temporary record endpoint. -/
def texOriginalLateDirectActualResetPut {p h : Nat} (hp : 0<p) (filler : Fin p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Fin (2*TexOriginalDirectDonorA p h) :=
  let V := texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
  V.symm (stationaryTaggedSlotPut hp (V w) filler 0)

def texOriginalLateDirectActualRecordEdgePut {p h : Nat} (edge : Fin 2)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Fin (2*TexOriginalDirectDonorA p h) :=
  stationarySlotWord edge (stationarySlotOld (by decide : 0<2) w)

theorem texOriginalLateDirectActualResetPutFields {p h : Nat} (hp : 0<p) (filler : Fin p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) :
    let V := texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let z := texOriginalLateDirectActualResetPut hp filler w
    stationaryTaggedSlotOld hp (V z)=stationaryTaggedSlotOld hp (V w) ∧
    stationaryTaggedSlotData hp (V z)=filler ∧
    stationarySlotPayload (by decide : 0<2) z=0 := by
  intro V z
  have q : V z=stationaryTaggedSlotPut hp (V w) filler 0 := Equiv.apply_symm_apply V _
  have edge := (texOriginalLateDirectWritebackAViewFields hp z).1
  rw [q] at edge
  refine ⟨?_,?_,?_⟩
  · rw [q]
    simp only [stationaryTaggedSlotOld,stationaryTaggedSlotPut,stationarySlotOld_word]
  · rw [q]
    simp only [stationaryTaggedSlotData,stationaryTaggedSlotPut,stationarySlotOld_word,stationarySlotPayload_word]
  · rw [←edge]
    exact stationarySlotPayload_word (by decide : 0<2) _ _

theorem texOriginalLateDirectActualRecordEdgePutFields {p h : Nat} (hp : 0<p)
    (edge : Fin 2) (w : Fin (2*TexOriginalDirectDonorA p h)) :
    let V := texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let z := texOriginalLateDirectActualRecordEdgePut edge w
    stationaryTaggedSlotOld hp (V z)=stationaryTaggedSlotOld hp (V w) ∧
    stationaryTaggedSlotData hp (V z)=stationaryTaggedSlotData hp (V w) ∧
    stationarySlotPayload (by decide : 0<2) z=edge := by
  intro V z
  have raw : stationarySlotOld (by decide : 0<2) z=stationarySlotOld (by decide : 0<2) w :=
    stationarySlotOld_word (by decide : 0<2) _ _
  obtain ⟨_,payload,old⟩ := texOriginalLateDirectWritebackAViewFields hp z
  obtain ⟨_,priorPayload,priorOld⟩ := texOriginalLateDirectWritebackAViewFields hp w
  refine ⟨?_,?_,stationarySlotPayload_word (by decide : 0<2) _ _⟩
  · rw [old,priorOld,raw]
  · rw [payload,priorPayload,raw]

end TwoTapes.Physical.Preparation
