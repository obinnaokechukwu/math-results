module
public import WindowTexActualInitialLaneStationaryAndGuideCustodyMaterial
public import WindowTexActualEnlargedFirstSignGrantsAndClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- True parked D raw/left and W-left survive actual reflection,
optional outer mirror cleanup and sign author. This is the exact
post-sign chart required by the paid stationary-high author, and
the preserved D raw supplies the true returned mark and recordEnd
rather than any inference from the chosen sign. -/
theorem texActualInitialLaneStationaryToHighInputMaterial {b r : Nat}
    (hg : 0<r)
    (before reflected cleaned signed : Int→Fin (TexEpochRecordGuideSize r*b))
    (Dp W mirror : Int) (L : Nat)
    (stationBefore : Dp+Int.ofNat (4*L)<W) (wBefore : W≤mirror)
    (reflectStation : ∀ i≤4*L,reflected (Dp+Int.ofNat i)=before (Dp+Int.ofNat i))
    (reflectPayload : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflected z)=stationarySlotPayload (texEpochRecordGuidePos hg) (before z))
    (cleanExterior : ∀ z,z≠mirror → cleaned z=reflected z)
    (signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (signed z)=stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z))
    (signLeft : ∀ z,texEpochRecordLeftRead hg (signed z)=texEpochRecordLeftRead hg (cleaned z)) :
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (signed (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (before (Dp+Int.ofNat i))) ∧
    (∀ z,z≠mirror → texEpochRecordLeftRead hg (signed z)=texEpochRecordLeftRead hg (before z)) := by
  refine ⟨?_,?_⟩
  · intro i h
    let z:=Dp+Int.ofNat i
    have below : z<mirror :=
      ((Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt stationBefore).trans_le wBefore
    change stationarySlotOld (texEpochRecordGuidePos hg) (signed z)=stationarySlotOld (texEpochRecordGuidePos hg) (before z)
    exact (signRaw z).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos hg))
      ((cleanExterior z (ne_of_lt below)).trans (reflectStation i h)))
  · intro z h
    rw [signLeft,cleanExterior z h]
    unfold texEpochRecordLeftRead
    rw [reflectPayload]

end TwoTapes.Physical.Preparation
