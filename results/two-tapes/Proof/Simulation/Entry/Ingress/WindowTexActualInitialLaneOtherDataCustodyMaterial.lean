module
public import WindowTexActualEpochIncomingSlotLens
public import WindowTexActualSelectedFirstReflect36Material
public import WindowTexActualSelectedTrailingAndInitialWindowOtherACustodyMaterial
public import WindowTexActualSelectedIncoming24MeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual selected datum does not depend on the external slot1
cap bit. This is the literal physical raw endpoint projection,
not equality inferred from the unrelated protected observer. -/
theorem texActualInitialLaneDatumRawFactorsMaterial {a p k g : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (x y : Fin (TexActualSuccessShiftA p a)) (lane : Fin k)
    (held : stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y) :
    texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E x lane=
      texEpochIncomingSlotDatum hp E y lane := by
  unfold texEpochIncomingSlotDatum texOriginalDirectActualAFieldOrder texOriginalDirectEndpointOld
  simp only [Equiv.coe_fn_mk,stationarySlotOld_word]
  rw [held]

/-- Each actual measured lane modifies only its own logical datum
on A and B. A raw reflection authors the outer cap but retains
the actual inner datum; all other selected writes provide their
native other-lane equality, and remaining phases echo A or retain
raw B. Thus previously distributed lists and W windows actually
survive every later selected lane. -/
theorem texActualInitialLaneOtherDataCustodyMaterial {a p b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (hg : 0<r) (lane : Fin k)
    (beforeA orderA reflectA broadcastA incomingA trailingA finalA : Int→Fin (TexActualSuccessShiftA p a))
    (beforeB reflectB cleanedB signedB highB clearB trailingB finalB : Int→Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (orderOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (orderA z) j=
      texEpochIncomingSlotDatum hp E (beforeA z) j)
    (reflectRawA : ∀ z,stationarySlotOld (by decide : 0<2) (reflectA z)=stationarySlotOld (by decide : 0<2) (orderA z))
    (broadcastOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (broadcastA z) j=texEpochIncomingSlotDatum hp E (reflectA z) j)
    (incomingOther : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (incomingA z) j=texEpochIncomingSlotDatum hp E (broadcastA z) j)
    (trailOtherA : ∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (trailingA z) j=texEpochIncomingSlotDatum hp E (incomingA z) j)
    (backA : finalA=trailingA)
    (reflectOtherB : ∀ j≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (reflectB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)) j)
    (cleanRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleanedB z)=stationarySlotOld (texEpochRecordGuidePos hg) (reflectB z))
    (signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (signedB z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleanedB z))
    (highRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (highB z)=stationarySlotOld (texEpochRecordGuidePos hg) (signedB z))
    (clearRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (clearB z)=stationarySlotOld (texEpochRecordGuidePos hg) (highB z))
    (trailOtherB : ∀ j≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (trailingB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (clearB z)) j)
    (backB : finalB=trailingB) :
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (finalA z) j=texEpochIncomingSlotDatum hp E (beforeA z) j) ∧
    (∀ j≠lane,∀ z,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (finalB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (beforeB z)) j) := by
  refine ⟨?_,?_⟩
  · intro j ne z
    rw [backA,trailOtherA j ne z,incomingOther j ne z,broadcastOther j ne z]
    exact (texActualInitialLaneDatumRawFactorsMaterial hp E _ _ j (reflectRawA z)).trans (orderOther j ne z)
  · intro j ne z
    rw [backB,trailOtherB j ne z,clearRaw z,highRaw z,signRaw z,cleanRaw z]
    exact reflectOtherB j ne z

end TwoTapes.Physical.Preparation
