module
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexOriginalWindowCopybackActualLaneFields
public import WindowTexActualEpochLaneGuideLens
public import WindowTexActualSuccessShiftCapPairMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write the actual whole returned tuple into the selected A
record view, echoing its old field, record endpoint and outer cap.
The payload is the one physically scanned B record letter. -/
def texActualMovingReturnedWholePutMaterial {p h:Nat} (hp:0<p)
    (w:Fin (2*TexOriginalDirectDonorA p h)) (value:Fin p) :
    Fin (2*TexOriginalDirectDonorA p h) :=
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let x:=view w
  let body:=texOriginalDirectEndpointOld x
  view.symm (stationarySlotWord (texOriginalDirectEndpointBit x)
    (stationaryTaggedSlotPut hp body value (stationaryTaggedSlotLast body)))

theorem texActualMovingReturnedWholePutFieldsMaterial {p h k g:Nat}
    (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g)
    (w:Fin (2*TexOriginalDirectDonorA p h)) (value:Fin p) :
    let y:=texActualMovingReturnedWholePutMaterial hp w value
    texEpochIncomingSlotProtected hp y=texEpochIncomingSlotProtected hp w ∧
    (∀ j,texEpochIncomingSlotDatum hp E y j=E value j) := by
  intro y
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let x:=view w
  let old:=texOriginalDirectEndpointOld x
  have viewEq:view y=stationarySlotWord (texOriginalDirectEndpointBit x)
      (stationaryTaggedSlotPut hp old value (stationaryTaggedSlotLast old)):=view.apply_symm_apply _
  have rawEq:texOriginalDirectEndpointOld (view y)=stationaryTaggedSlotPut hp old value (stationaryTaggedSlotLast old):=by
    rw [viewEq]
    exact stationarySlotOld_word (by decide : 0<2) _ _
  have edgeEq:texOriginalDirectEndpointBit (view y)=texOriginalDirectEndpointBit x:=by
    rw [viewEq]
    exact stationarySlotPayload_word (by decide : 0<2) _ _
  obtain ⟨held,data,last⟩:=stationaryTaggedSlotPutFields hp old value (stationaryTaggedSlotLast old)
  refine ⟨?_,?_⟩
  · change (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view y)),
      stationaryTaggedSlotLast (texOriginalDirectEndpointOld (view y)),texOriginalDirectEndpointBit (view y))=_
    rw [rawEq,held,last,edgeEq]
    rfl
  · intro j
    change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view y))) j=_
    rw [rawEq,data]

/-- Actual increasing returned readback row: A physical outer cap
terminates, both heads advance on ordinary rows, B raw letter echoes
and all obsolete alignment lanes are explicitly cleared. -/
def texActualMovingReturnedReadbackTableMaterial {p a b k r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) :
    Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  fun q x y=>if q=0 then
    let raw:=stationarySlotOld (texEpochRecordGuidePos hg) y
    let body:=unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw))
    let value:=stationaryTaggedSlotData hp body
    let stop:=texEpochSlotOneWindowCap x
    ⟨if stop then 1 else 0,texActualMovingReturnedWholePutMaterial hp x value,
      texEpochLaneGuidePutAll D hg y (fun _=>false),
      if stop then .stay else .right,if stop then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texActualMovingReturnedReadbackActiveRowFieldsMaterial {p a b k g r:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg:0<r)
    (D:(Fin (k+1)→Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (x:Fin (TexActualSuccessShiftA p a)) (y:Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let row:=texActualMovingReturnedReadbackTableMaterial hp hd hh hr hg D 0 x y
    (∀ j,texEpochIncomingSlotDatum hp E row.writeA j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) y) j) ∧
    texEpochIncomingSlotProtected hp row.writeA=texEpochIncomingSlotProtected hp x ∧
    stationarySlotOld (texEpochRecordGuidePos hg) row.writeB=stationarySlotOld (texEpochRecordGuidePos hg) y ∧
    texEpochRecordLeftRead hg row.writeB=texEpochRecordLeftRead hg y ∧
    (∀ j,texEpochLaneGuideRead D hg row.writeB j=false) := by
  intro row
  let raw:=stationarySlotOld (texEpochRecordGuidePos hg) y
  let value:=stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr raw)))
  have f:=texActualMovingReturnedWholePutFieldsMaterial hp E x value
  have g:=texEpochLaneGuidePutAllFields D hg y (fun _=>false)
  exact ⟨f.2,f.1,g.2.2.1,g.2.1,g.1⟩

end TwoTapes.Physical.Preparation
