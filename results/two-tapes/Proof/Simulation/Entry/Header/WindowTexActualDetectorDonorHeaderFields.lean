module
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
public import WindowUnaryStationarySourceDrivenCopy
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalDirectEndpointRead {a : Nat} (w : Fin (TexOriginalDirectEndpointA a)) : Bool :=
  decide (texOriginalDirectEndpointBit w=1)

def texOriginalDirectEndpointPut {a : Nat}
    (w : Fin (TexOriginalDirectEndpointA a)) (bit : Fin 2) : Fin (TexOriginalDirectEndpointA a) :=
  stationarySlotWord bit (texOriginalDirectEndpointOld w)

theorem texOriginalDirectEndpointPutFields {a : Nat}
    (w : Fin (TexOriginalDirectEndpointA a)) (bit : Fin 2) :
    texOriginalDirectEndpointOld (texOriginalDirectEndpointPut w bit)=texOriginalDirectEndpointOld w ∧
    texOriginalDirectEndpointBit (texOriginalDirectEndpointPut w bit)=bit :=
  ⟨stationarySlotOld_word (by decide) _ _,stationarySlotPayload_word (by decide) _ _⟩

theorem texOriginalDirectEndpointClearMark {a : Nat} (w : Fin (TexOriginalDirectEndpointA a)) :
    texOriginalDirectEndpointRead (texOriginalDirectEndpointPut w 0)=false ∧
    texOriginalDirectEndpointRead (texOriginalDirectEndpointPut w 1)=true ∧
    texOriginalDirectEndpointOld (texOriginalDirectEndpointPut w 0)=texOriginalDirectEndpointOld w ∧
    texOriginalDirectEndpointOld (texOriginalDirectEndpointPut w 1)=texOriginalDirectEndpointOld w := by
  have z := texOriginalDirectEndpointPutFields w 0
  have o := texOriginalDirectEndpointPutFields w 1
  refine ⟨?_,?_,z.1,o.1⟩
  · unfold texOriginalDirectEndpointRead
    rw [z.2]
    decide
  · unfold texOriginalDirectEndpointRead
    rw [o.2]
    decide

def texOriginalDirectDonorField {p h : Nat} (hp : 0<p)
    (x : Fin (TexOriginalDirectDonorA p h)) : Fin (TexChildHeaderAlphabet h) :=
  stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)

def texOriginalDirectDonorPut {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (TexOriginalDirectDonorA p h)) (first last : Bool) :
    Fin (TexOriginalDirectDonorA p h) :=
  let raw := texOriginalDirectEndpointOld x
  let body := texOriginalDirectDonorField hp x
  let cell := stationarySlotWord (stationaryTaggedSlotData hp raw) (texHeaderPut hh body first last)
  let tagged := stationarySlotWord (stationaryTaggedSlotLast raw) cell
  stationarySlotWord (texOriginalDirectEndpointBit x) tagged

theorem texOriginalDirectDonorPutFields {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (TexOriginalDirectDonorA p h)) (first last : Bool) :
    let z := texOriginalDirectDonorPut hp hh x first last
    let H := texChildHeaderPackedWriter hh
    texOriginalDirectEndpointBit z=texOriginalDirectEndpointBit x ∧
    stationaryTaggedSlotLast (texOriginalDirectEndpointOld z)=
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld x) ∧
    stationaryTaggedSlotData hp (texOriginalDirectEndpointOld z)=
      stationaryTaggedSlotData hp (texOriginalDirectEndpointOld x) ∧
    H.preserved (texOriginalDirectDonorField hp z)=H.preserved (texOriginalDirectDonorField hp x) ∧
    H.token (texOriginalDirectDonorField hp z)=true ∧
    H.first (texOriginalDirectDonorField hp z)=first ∧ H.last (texOriginalDirectDonorField hp z)=last := by
  intro z H
  let raw := texOriginalDirectEndpointOld x
  let cell := stationarySlotWord (stationaryTaggedSlotData hp raw)
    (texHeaderPut hh (texOriginalDirectDonorField hp x) first last)
  let tagged := stationarySlotWord (stationaryTaggedSlotLast raw) cell
  have old : texOriginalDirectEndpointOld z=tagged := stationarySlotOld_word (by decide) _ _
  have nest : stationarySlotOld (by decide : 0<2) tagged=cell := stationarySlotOld_word (by decide) _ _
  have rawHeader : texOriginalDirectDonorField hp z=
      texHeaderPut hh (texOriginalDirectDonorField hp x) first last := by
    change stationarySlotOld hp (stationarySlotOld (by decide : 0<2) (texOriginalDirectEndpointOld z))=_
    rw [old,nest]
    exact stationarySlotOld_word hp _ _
  have fields := H.exact (texOriginalDirectDonorField hp x) first last
  refine ⟨stationarySlotPayload_word (by decide) _ _,?_,?_,?_,?_,?_,?_⟩
  · rw [old]
    exact stationarySlotPayload_word (by decide) _ _
  · change stationarySlotPayload hp (stationarySlotOld (by decide : 0<2) (texOriginalDirectEndpointOld z))=_
    rw [old,nest]
    exact stationarySlotPayload_word hp _ _
  · rw [rawHeader]
    exact fields.2.2.2
  · rw [rawHeader]
    exact fields.1
  · rw [rawHeader]
    exact fields.2.1
  · rw [rawHeader]
    exact fields.2.2.1

end TwoTapes.Physical.Preparation
