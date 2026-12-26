module
public import WindowTexActualR6EnlargedCleanGuidedStartupIndexedChartMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Exact physical W guide custody through first actual
order, mirror seek, reflection, broadcast and cleanup.
Reflection writes a real raw lane record on the short
deposit, so use its actual independent guide payload
equality, not an invalid whole raw-B equality. -/
theorem texActualEnlargedFirstSignGuideCustodyMaterial {b k g : Nat}
    (D : (Fin (k+1)→Bool)≃Fin g) (hg : 0<g)
    (cue order atMirror reflected broadcast cleaned ready : Int→Fin (TexEpochRecordGuideSize g*b))
    (W mirror : Int) (m : Nat)
    (orderEcho : order=cue) (reachEcho : atMirror=order)
    (reflectGuides : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflected z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (atMirror z))
    (broadcastEcho : broadcast=reflected)
    (cleanExterior : ∀ z,z≠mirror → cleaned z=broadcast z)
    (readyEcho : ready=cleaned)
    (incoming : ∀ z,W≤z→z<mirror→
      texEpochRecordLeftRead hg (cue z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (cue z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (cue z)=false) :
    (∀ z,z≠mirror → stationarySlotPayload (texEpochRecordGuidePos hg) (ready z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (cue z)) ∧
    (∀ z,W≤z→z<mirror→
      texEpochRecordLeftRead hg (ready z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg (ready z) l=decide (l=Fin.last k ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg (ready z)=false) := by
  have held (z : Int) (off : z≠mirror) : stationarySlotPayload (texEpochRecordGuidePos hg) (ready z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (cue z) := by
    rw [readyEcho,cleanExterior z off,broadcastEcho,reflectGuides z,reachEcho,orderEcho]
  refine ⟨held,?_⟩
  intro z lo hi
  have same:=held z (ne_of_lt hi)
  have chart:=incoming z lo hi
  unfold texEpochMirrorHighMarker texEpochRecordLeftRead texEpochLaneGuideRead texEpochRecordGuideRead at chart ⊢
  rw [same]
  exact chart

end TwoTapes.Physical.Preparation
