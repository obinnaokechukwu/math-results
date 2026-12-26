module
public import WindowTexActualEpochIncomingSlotLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- During incoming preparation only, the existing selected
scratch tuple validity bit is the physical displacement template
prefix; the staging endpoint is the m-strip finish; the separate
outer endpoint marks the active cohort's final sentinel. These
scratch fields are used before child record staging and are
subsequently reauthored. No persistent header/nav field is
reused for the temporary template. -/
def texEpochIncomingTemplatePrefix {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Bool :=
  (texEpochIncomingSlotDatum hp E w lane).2

def texEpochIncomingTemplateFinish {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Bool :=
  decide (stationaryTaggedSlotLast (texOriginalDirectEndpointOld
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w))=(1:Fin 2))

def texEpochIncomingTemplateStop {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Bool :=
  decide (texOriginalDirectEndpointBit
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w)=(1:Fin 2))

def texEpochIncomingTemplateBody {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) :=
  stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w))

def texEpochIncomingTemplateStamp {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (pref finish stop : Bool) :
    Fin (2*TexOriginalDirectDonorA p h) :=
  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let x := view w
  let raw := texOriginalDirectEndpointOld x
  let dst := texOriginalWriteRetainedTrack E lane
    ((E (stationaryTaggedSlotData hp raw) lane).1,pref) (stationaryTaggedSlotData hp raw)
  view.symm (stationarySlotWord (if stop then (1:Fin 2) else 0)
    (stationaryTaggedSlotPut hp raw dst (if finish then (1:Fin 2) else 0)))

theorem texEpochIncomingTemplateStampFields {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (pref finish stop : Bool) :
    let y := texEpochIncomingTemplateStamp hp E lane w pref finish stop
    texEpochIncomingTemplatePrefix hp E lane y=pref ∧
    texEpochIncomingTemplateFinish hp y=finish ∧ texEpochIncomingTemplateStop hp y=stop ∧
    texEpochIncomingTemplateBody hp y=texEpochIncomingTemplateBody hp w ∧
    (texEpochIncomingSlotDatum hp E y lane).1=(texEpochIncomingSlotDatum hp E w lane).1 ∧
    (∀ j≠lane,texEpochIncomingSlotDatum hp E y j=texEpochIncomingSlotDatum hp E w j) := by
  intro y
  let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let raw := texOriginalDirectEndpointOld (view w)
  let v : Fin g×Bool := ((E (stationaryTaggedSlotData hp raw) lane).1,pref)
  let dst := texOriginalWriteRetainedTrack E lane v (stationaryTaggedSlotData hp raw)
  have viewEq : view y=stationarySlotWord (if stop then (1:Fin 2) else 0)
    (stationaryTaggedSlotPut hp raw dst (if finish then (1:Fin 2) else 0)) := view.apply_symm_apply _
  have rawEq : texOriginalDirectEndpointOld (view y)=
      stationaryTaggedSlotPut hp raw dst (if finish then (1:Fin 2) else 0) := by
    rw [viewEq]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have edgeEq : texOriginalDirectEndpointBit (view y)=(if stop then (1:Fin 2) else 0) := by
    rw [viewEq]
    exact stationarySlotPayload_word (by decide : 0<2) _ _
  obtain ⟨old,data,edge⟩ := stationaryTaggedSlotPutFields hp raw dst (if finish then (1:Fin 2) else 0)
  have fields (j : Fin k) : texEpochIncomingSlotDatum hp E y j=
      if j=lane then v else texEpochIncomingSlotDatum hp E w j := by
    change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view y))) j=_
    rw [rawEq,data]
    exact texOriginalWriteRetainedTrackFields E lane j v (stationaryTaggedSlotData hp raw)
  have datum := (fields lane).trans (ite_eq_left rfl)
  refine ⟨congrArg Prod.snd datum,?_,?_,?_,(congrArg Prod.fst datum).trans (show v.1=(texEpochIncomingSlotDatum hp E w lane).1 from rfl),?_⟩
  · unfold texEpochIncomingTemplateFinish
    change decide (stationaryTaggedSlotLast (texOriginalDirectEndpointOld (view y))=(1:Fin 2))=finish
    rw [rawEq,edge]
    cases finish <;> decide
  · unfold texEpochIncomingTemplateStop
    change decide (texOriginalDirectEndpointBit (view y)=(1:Fin 2))=stop
    rw [edgeEq]
    cases stop <;> decide
  · unfold texEpochIncomingTemplateBody
    change stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view y))=_
    rw [rawEq]
    exact old
  · intro j ne
    exact (fields j).trans (ite_eq_right ne)

/-- The incoming assignment updates its selected validity digit
to precisely the already authored prefix. It therefore preserves
the actual template prefix/end/last-sentinel observations, not
just an abstract raw field predicate. -/
theorem texEpochIncomingAssignmentKeepsTemplate {p h k g : Nat} (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (w : Fin (2*TexOriginalDirectDonorA p h)) (glyph : Fin g) :
    let y := texEpochIncomingSlotPut hp E lane w (glyph,texEpochIncomingTemplatePrefix hp E lane w)
    texEpochIncomingTemplatePrefix hp E lane y=texEpochIncomingTemplatePrefix hp E lane w ∧
    texEpochIncomingTemplateFinish hp y=texEpochIncomingTemplateFinish hp w ∧
    texEpochIncomingTemplateStop hp y=texEpochIncomingTemplateStop hp w ∧
    texEpochIncomingTemplateBody hp y=texEpochIncomingTemplateBody hp w := by
  intro y
  have f := texEpochIncomingSlotPutFields hp E lane w (glyph,texEpochIncomingTemplatePrefix hp E lane w)
  have prefEq := congrArg Prod.snd ((f.2 lane).trans (ite_eq_left rfl))
  have finishEq := congrArg (fun z=>z.2.1) f.1
  have stopEq := congrArg (fun z=>z.2.2) f.1
  have bodyEq := congrArg Prod.fst f.1
  exact ⟨prefEq,congrArg (fun z : Fin 2=>decide (z=1)) finishEq,
    congrArg (fun z : Fin 2=>decide (z=1)) stopEq,bodyEq⟩

end TwoTapes.Physical.Preparation
