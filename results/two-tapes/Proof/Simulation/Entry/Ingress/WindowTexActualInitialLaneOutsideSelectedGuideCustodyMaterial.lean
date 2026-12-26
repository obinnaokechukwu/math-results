module
public import WindowTexActualInitialLaneWAndSignGuideCustodyMaterial
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual selected guide cleanliness outside the W window survives
each physical initial lane. Sign writes alter only Fin.last,
high/clear stay in D, trailing writes only D and the W strip;
the actual last mirror cleanup clears every guide. This is the
genuine moving entrance no-stale-guide chart, not inferred from
the record-left and extra guide conjunction. -/
theorem texActualInitialLaneOutsideSelectedGuideCustodyMaterial {b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (before reflected cleaned signed high cleared trailing final : Int→Fin (TexEpochRecordGuideSize r*b))
    (Dp W mirror trailingAt : Int) (L m : Nat) (lastLane : Bool)
    (stationBefore : Dp+Int.ofNat (4*L)<W) (trailCap : trailingAt≤Dp+Int.ofNat (4*L))
    (oldClean : ∀ l : Fin k,∀ z,W+Int.ofNat (6*m)<z → z≤mirror → texEpochLaneGuideRead G hg (before z) l.castSucc=false)
    (reflectPayload : ∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reflected z)=stationarySlotPayload (texEpochRecordGuidePos hg) (before z))
    (cleanupExterior : ∀ z,z≠mirror → cleaned z=reflected z)
    (cleanupClear : lastLane=true → ∀ l,texEpochLaneGuideRead G hg (cleaned mirror) l=false)
    (cleanupEcho : lastLane=false → cleaned=reflected)
    (signOther : ∀ z,∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (signed z) l=texEpochLaneGuideRead G hg (cleaned z) l)
    (highExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → high z=signed z)
    (clearExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → cleared z=high z)
    (trailExterior : ∀ z,z≠trailingAt → (∀ i≤6*m,z≠W+Int.ofNat i) → trailing z=cleared z)
    (backEcho : final=trailing) :
    ∀ l : Fin k,∀ z,W+Int.ofNat (6*m)<z → z≤mirror → texEpochLaneGuideRead G hg (final z) l.castSucc=false := by
  intro l z lo hi
  have Wz : W<z := (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans_lt lo
  have awayD (i : Nat) (h : i≤4*L) : z≠Dp+Int.ofNat i :=
    ne_of_gt (((Int.add_le_add_left (Int.ofNat_le.mpr h) Dp).trans_lt stationBefore).trans Wz)
  have awayTrail : z≠trailingAt := ne_of_gt (trailCap.trans_lt (stationBefore.trans Wz))
  have awayW (i : Nat) (h : i≤6*m) : z≠W+Int.ofNat i :=
    ne_of_gt ((Int.add_le_add_left (Int.ofNat_le.mpr h) W).trans_lt lo)
  have other : l.castSucc≠Fin.last k := by
    intro same
    have v:=congrArg (fun i : Fin (k+1)=>i.val) same
    change l.val=k at v
    exact (Nat.ne_of_lt l.isLt) v
  have reflectClean : texEpochLaneGuideRead G hg (reflected z) l.castSucc=false := by
    unfold texEpochLaneGuideRead texEpochRecordGuideRead
    rw [reflectPayload]
    exact oldClean l z lo hi
  rw [backEcho,trailExterior z awayTrail awayW,clearExterior z awayD,highExterior z awayD,signOther z _ other]
  by_cases atMirror : z=mirror
  · cases lastLane with
    | false=>rw [cleanupEcho rfl]; exact reflectClean
    | true=>rw [atMirror]; exact cleanupClear rfl _
  · rw [cleanupExterior z atMirror]
    exact reflectClean

end TwoTapes.Physical.Preparation
