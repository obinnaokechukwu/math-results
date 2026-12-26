module
public import WindowTexActualEpochMirrorHighDeposit
public import WindowTexActualEnlargedAnyLaneSignAtReachedMaterial
public import WindowTexActualEnlargedStationaryHighAtReachedMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual per-lane physical W and sign guide update. The
current sign is authored at its true distinct position; earlier
signs and W-left/high survive. The real mirror is cleared only
in the last-lane cleanup and is never inferred anew from data.
All equalities are the independent fields of true measured
physical phase receipts. -/
theorem texActualInitialLaneWAndSignGuideCustodyMaterial {b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (before reflected cleaned signed high cleared trailing final : Int→Fin (TexEpochRecordGuideSize r*b))
    (W sign mirror : Int) (negative lastLane : Bool)
    (reflectPayload : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflected z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (before z))
    (cleanupExterior : ∀ z,z≠mirror → cleaned z=reflected z)
    (cleanupClear : lastLane=true → texEpochRecordLeftRead hg (cleaned mirror)=false ∧
      ∀ j,texEpochLaneGuideRead G hg (cleaned mirror) j=false)
    (cleanupEcho : lastLane=false → cleaned=reflected)
    (signLeft : ∀ z,texEpochRecordLeftRead hg (signed z)=texEpochRecordLeftRead hg (cleaned z))
    (signRead : texEpochLaneGuideRead G hg (signed sign) (Fin.last k)=negative)
    (signExterior : ∀ z,z≠sign → signed z=cleaned z)
    (highOutside : ∀ z,W≤z → high z=signed z)
    (clearOutside : ∀ z,W≤z → cleared z=high z)
    (trailHeld : ∀ z,texEpochRecordLeftRead hg (trailing z)=texEpochRecordLeftRead hg (cleared z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (trailing z) l=texEpochLaneGuideRead G hg (cleared z) l)
    (backEcho : final=trailing) :
    (∀ z,W≤z → z≤mirror →texEpochRecordLeftRead hg (final z)=
      (if z=mirror ∧ lastLane=true then false else texEpochRecordLeftRead hg (before z))) ∧
    (∀ z,W≤z → z≤mirror →texEpochLaneGuideRead G hg (final z) (Fin.last k)=
      (if z=sign then negative else if z=mirror∧lastLane=true then false else
        texEpochLaneGuideRead G hg (before z) (Fin.last k))) := by
  have reflectLeft (z : Int) : texEpochRecordLeftRead hg (reflected z)=texEpochRecordLeftRead hg (before z) := by
    unfold texEpochRecordLeftRead
    rw [reflectPayload]
  have reflectExtra (z : Int) : texEpochLaneGuideRead G hg (reflected z) (Fin.last k)=
      texEpochLaneGuideRead G hg (before z) (Fin.last k) := by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [reflectPayload]
  have extraNe : Fin.last k≠lane.castSucc := by
    intro same
    have e:=congrArg (fun i : Fin (k+1)=>i.val) same
    change k=lane.val at e
    omega
  have afterLeft (z : Int) (h : W≤z) : texEpochRecordLeftRead hg (final z)=texEpochRecordLeftRead hg (cleaned z) := by
    rw [backEcho]
    exact (trailHeld z).1.trans ((congrArg (texEpochRecordLeftRead hg) ((clearOutside z h).trans (highOutside z h))).trans (signLeft z))
  have afterExtra (z : Int) (h : W≤z) : texEpochLaneGuideRead G hg (final z) (Fin.last k)=
      texEpochLaneGuideRead G hg (signed z) (Fin.last k) := by
    rw [backEcho]
    exact ((trailHeld z).2 _ extraNe).trans (congrArg (fun w=>texEpochLaneGuideRead G hg w (Fin.last k))
      ((clearOutside z h).trans (highOutside z h)))
  have cleanLeft (z : Int) : texEpochRecordLeftRead hg (cleaned z)=
      (if z=mirror∧lastLane=true then false else texEpochRecordLeftRead hg (before z)) := by
    by_cases same : z=mirror
    · subst z
      cases lastLane
      · rw [cleanupEcho rfl,reflectLeft]
        simp
      · simpa using (cleanupClear rfl).1
    · rw [cleanupExterior z same,reflectLeft]
      simp [same]
  have cleanExtra (z : Int) : texEpochLaneGuideRead G hg (cleaned z) (Fin.last k)=
      (if z=mirror∧lastLane=true then false else texEpochLaneGuideRead G hg (before z) (Fin.last k)) := by
    by_cases same : z=mirror
    · subst z
      cases lastLane
      · rw [cleanupEcho rfl,reflectExtra]
        simp
      · simpa using (cleanupClear rfl).2 (Fin.last k)
    · rw [cleanupExterior z same,reflectExtra]
      simp [same]
  refine ⟨fun z h _=>(afterLeft z h).trans (cleanLeft z),?_⟩
  intro z h _
  rw [afterExtra z h]
  by_cases same : z=sign
  · rw [same,ite_eq_left rfl]
    exact signRead
  · rw [ite_eq_right same,signExterior z same]
    exact cleanExtra z

end TwoTapes.Physical.Preparation
