module
public import WindowTexActualSelectedTrailingAndInitialWindowGuideCustodyMaterial
public import WindowTexActualSelectedClearStationaryAndReturnA1Material
public import WindowTexActualEnlargedStationaryHighAtReachedMaterial
public import WindowTexActualSelectedFirstCleanupRewindMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Genuine one-lane stationary data and other-lane entering cues
through the actual signed phase chain. The native reflection
exterior protects D, cleanup only can alter mirror, sign/high
author preserve raw B, clear and trailing write only selected
guide fields. This is a field-custody adapter for actual measured
receipts, not a claim of an independently supplied trace. -/
theorem texActualInitialLaneStationaryAndGuideCustodyMaterial {b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (before reflected cleaned signed high cleared trailing final : Int→Fin (TexEpochRecordGuideSize r*b))
    (Dp mirror : Int) (L : Nat)
    (outsideMirror : ∀ i≤4*L,Dp+Int.ofNat i≠mirror)
    (reflectStation : ∀ i≤4*L,reflected (Dp+Int.ofNat i)=before (Dp+Int.ofNat i))
    (cleanupExterior : ∀ z,z≠mirror → cleaned z=reflected z)
    (signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (signed z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (cleaned z))
    (signLeft : ∀ z,texEpochRecordLeftRead hg (signed z)=texEpochRecordLeftRead hg (cleaned z))
    (signOther : ∀ z,∀ l : Fin (k+1),l≠Fin.last k →
      texEpochLaneGuideRead G hg (signed z) l=texEpochLaneGuideRead G hg (cleaned z) l)
    (highHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (high z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (signed z) ∧
      texEpochRecordLeftRead hg (high z)=texEpochRecordLeftRead hg (signed z) ∧
      ∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (high z) l=texEpochLaneGuideRead G hg (signed z) l)
    (clearHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (cleared z)=
      stationarySlotOld (texEpochRecordGuidePos hg) (high z) ∧
      texEpochRecordLeftRead hg (cleared z)=texEpochRecordLeftRead hg (high z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (cleared z) l=texEpochLaneGuideRead G hg (high z) l)
    (trailRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (trailing (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (cleared (Dp+Int.ofNat i)))
    (trailHeld : ∀ z,texEpochRecordLeftRead hg (trailing z)=texEpochRecordLeftRead hg (cleared z) ∧
      ∀ l : Fin (k+1),l≠lane.castSucc → texEpochLaneGuideRead G hg (trailing z) l=texEpochLaneGuideRead G hg (cleared z) l)
    (backEcho : final=trailing) :
    (∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (final (Dp+Int.ofNat i))=
      stationarySlotOld (texEpochRecordGuidePos hg) (before (Dp+Int.ofNat i))) ∧
    (∀ i≤4*L,texEpochRecordLeftRead hg (final (Dp+Int.ofNat i))=
      texEpochRecordLeftRead hg (before (Dp+Int.ofNat i))) ∧
    (∀ j : Fin k,j≠lane → ∀ i≤4*L,texEpochLaneGuideRead G hg (final (Dp+Int.ofNat i)) j.castSucc=
      texEpochLaneGuideRead G hg (before (Dp+Int.ofNat i)) j.castSucc) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    let z:=Dp+Int.ofNat i
    rw [backEcho]
    exact (trailRaw i h).trans ((clearHeld z).1.trans ((highHeld z).1.trans
      ((signRaw z).trans (congrArg (stationarySlotOld (texEpochRecordGuidePos hg))
        ((cleanupExterior z (outsideMirror i h)).trans (reflectStation i h))))))
  · intro i h
    let z:=Dp+Int.ofNat i
    rw [backEcho]
    exact (trailHeld z).1.trans ((clearHeld z).2.1.trans ((highHeld z).2.1.trans
      ((signLeft z).trans (congrArg (texEpochRecordLeftRead hg)
        ((cleanupExterior z (outsideMirror i h)).trans (reflectStation i h))))))
  · intro j ne i h
    let z:=Dp+Int.ofNat i
    have notLast : j.castSucc≠Fin.last k := by
      intro same
      have eq:=congrArg Fin.val same
      change j.val=k at eq
      exact (Nat.ne_of_lt j.isLt) eq
    have ownNe : j.castSucc≠lane.castSucc := by
      intro same
      have valEq : j.val=lane.val := congrArg (fun i : Fin (k+1)=>i.val) same
      exact ne (Fin.ext valEq)
    rw [backEcho]
    exact ((trailHeld z).2 _ ownNe).trans (((clearHeld z).2.2 _ ownNe).trans
      (((highHeld z).2.2 _ notLast).trans ((signOther z _ notLast).trans
        (congrArg (fun w=>texEpochLaneGuideRead G hg w j.castSucc)
          ((cleanupExterior z (outsideMirror i h)).trans (reflectStation i h))))))

end TwoTapes.Physical.Preparation
