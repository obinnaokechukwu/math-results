module
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexActualGuidedDepositWholeRecordMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual five protected components of the original selected A
word. This new explicit name records the literal currently verified
field operations; it is not an alias of an unavailable historical
protected tuple. -/
def texActualDonorProtectedMaterial {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (2*TexOriginalDirectDonorA p h)) : Fin 2 × Fin 2 × Fin 2 × Fin p × Fin h :=
  let raw:=stationarySlotOld (by decide : 0<2) x
  let H:=texChildHeaderPackedWriter hh
  (stationarySlotPayload (by decide : 0<2) x,
    texOriginalDirectEndpointBit raw,
    stationaryTaggedSlotLast (texOriginalDirectEndpointOld raw),
    stationaryTaggedSlotData hp (texOriginalDirectEndpointOld raw),
    H.preserved (texOriginalDirectDonorField hp raw))

/-- The actual original corrected donor writer holds exactly these
five fields while independently authoring the new exponent token. -/
theorem texActualDonorProtectedWriteMaterial {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (2*TexOriginalDirectDonorA p h)) (first last : Bool) :
    texActualDonorProtectedMaterial hp hh (texOriginalActualAWriteCorrectedDonor hp hh x first last)=
      texActualDonorProtectedMaterial hp hh x := by
  obtain ⟨a,b,c,d,e,_,_,_⟩:=texOriginalActualAWriteCorrectedDonorFields hp hh x first last
  unfold texActualDonorProtectedMaterial
  dsimp only
  rw [a,b,c,d,e]

/-- The data read used by the actually verified guided deposit is
the same original protected data digit after the genuine scan-view
radix permutation. -/
theorem texActualDonorProtectedDataMaterial {p h : Nat} (hp : 0<p) (hh : 0<h)
    (x : Fin (2*TexOriginalDirectDonorA p h)) :
    texActualGuidedDepositDataMaterial hp x=(texActualDonorProtectedMaterial hp hh x).2.2.2.1 := by
  change stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (texOriginalDirectActualAFieldOrder
    (h:=TexChildHeaderAlphabet h) hp x))=
    stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (stationarySlotOld (by decide : 0<2) x))
  unfold texOriginalDirectEndpointOld
  simp only [texOriginalDirectActualAFieldOrder,Equiv.coe_fn_mk,stationarySlotOld_word]
  unfold stationaryTaggedSlotData
  simp only [texOriginalDirectOldAFieldOrder,Equiv.coe_fn_mk,stationarySlotOld_word,
    stationarySlotPayload_word,texEpochActualSlotSplit]

end TwoTapes.Physical.Preparation
