module

public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Existing guide-plus-frame view of the actual once-fixed physical word.
This removes only the independently reserved record-left bit in a read
projection; the machine word itself remains in the original carrier. -/
def texEpochLaneGuideOldView {r b : Nat} (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) : Fin (r*b) :=
  stationarySlotWord (texEpochRecordGuideRead hr w)
    (stationarySlotOld (texEpochRecordGuidePos hr) w)

theorem texEpochLaneGuideOldViewFields {r b : Nat} (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) :
    stationarySlotPayload hr (texEpochLaneGuideOldView hr w)=
      texEpochRecordGuideRead hr w ∧
    stationarySlotOld hr (texEpochLaneGuideOldView hr w)=
      stationarySlotOld (texEpochRecordGuidePos hr) w := by
  exact ⟨stationarySlotPayload_word hr _ _,stationarySlotOld_word hr _ _⟩

def texEpochLaneGuideRead {n r b : Nat} (D : (Fin n → Bool) ≃ Fin r)
    (hr : 0<r) (w : Fin (TexEpochRecordGuideSize r*b)) (j : Fin n) : Bool :=
  D.symm (texEpochRecordGuideRead hr w) j

theorem texEpochLaneGuideReadOldView {n r b : Nat}
    (D : (Fin n → Bool) ≃ Fin r) (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (j : Fin n) :
    D.symm (stationarySlotPayload hr (texEpochLaneGuideOldView hr w)) j =
      texEpochLaneGuideRead D hr w j := by
  exact congrArg (fun q => D.symm q j) (texEpochLaneGuideOldViewFields hr w).1

def texEpochLaneGuidePutAll {n r b : Nat} (D : (Fin n → Bool) ≃ Fin r)
    (hr : 0<r) (w : Fin (TexEpochRecordGuideSize r*b)) (f : Fin n → Bool) :
    Fin (TexEpochRecordGuideSize r*b) :=
  texEpochRecordGuidePut hr w (D f)

theorem texEpochLaneGuidePutAllFields {n r b : Nat}
    (D : (Fin n → Bool) ≃ Fin r) (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (f : Fin n → Bool) :
    let z := texEpochLaneGuidePutAll D hr w f
    (∀ j,texEpochLaneGuideRead D hr z j=f j) ∧
    texEpochRecordLeftRead hr z=texEpochRecordLeftRead hr w ∧
    stationarySlotOld (texEpochRecordGuidePos hr) z=
      stationarySlotOld (texEpochRecordGuidePos hr) w ∧
    texEpochLaneGuideOldView hr z=
      stationarySlotWord (D f) (stationarySlotOld hr (texEpochLaneGuideOldView hr w)) := by
  intro z
  have fields := texEpochRecordGuidePutFields hr w (D f)
  change texEpochRecordGuideRead hr z=D f ∧
    texEpochRecordLeftRead hr z=texEpochRecordLeftRead hr w ∧
    stationarySlotOld (texEpochRecordGuidePos hr) z=
      stationarySlotOld (texEpochRecordGuidePos hr) w at fields
  refine ⟨?_,fields.2.1,fields.2.2,?_⟩
  · intro j
    unfold texEpochLaneGuideRead
    rw [fields.1,D.symm_apply_apply]
  · unfold texEpochLaneGuideOldView
    rw [fields.1,fields.2.2,stationarySlotOld_word]

def texEpochLaneGuidePut {n r b : Nat} (D : (Fin n → Bool) ≃ Fin r)
    (hr : 0<r) (w : Fin (TexEpochRecordGuideSize r*b))
    (j : Fin n) (f : Bool) : Fin (TexEpochRecordGuideSize r*b) :=
  texEpochLaneGuidePutAll D hr w
    (fun i => if i=j then f else texEpochLaneGuideRead D hr w i)

theorem texEpochLaneGuidePutFields {n r b : Nat}
    (D : (Fin n → Bool) ≃ Fin r) (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (j : Fin n) (f : Bool) :
    let z := texEpochLaneGuidePut D hr w j f
    texEpochLaneGuideRead D hr z j=f ∧
    (∀ i,i≠j → texEpochLaneGuideRead D hr z i=texEpochLaneGuideRead D hr w i) ∧
    texEpochRecordLeftRead hr z=texEpochRecordLeftRead hr w ∧
    stationarySlotOld (texEpochRecordGuidePos hr) z=
      stationarySlotOld (texEpochRecordGuidePos hr) w := by
  intro z
  have fields := texEpochLaneGuidePutAllFields D hr w
    (fun i => if i=j then f else texEpochLaneGuideRead D hr w i)
  refine ⟨?_,?_,fields.2.1,fields.2.2.1⟩
  · exact (fields.1 j).trans (ite_eq_left rfl)
  · intro i h
    exact (fields.1 i).trans (ite_eq_right h)

theorem texEpochRecordLeftPutLaneGuideOldView {n r b : Nat}
    (D : (Fin n → Bool) ≃ Fin r) (hr : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (f : Bool) :
    let z := texEpochRecordLeftPut hr w f
    texEpochRecordLeftRead hr z=f ∧
    (∀ j,texEpochLaneGuideRead D hr z j=texEpochLaneGuideRead D hr w j) ∧
    texEpochLaneGuideOldView hr z=texEpochLaneGuideOldView hr w := by
  intro z
  have fields := texEpochRecordLeftPutFields hr w f
  refine ⟨fields.1,?_,?_⟩
  · intro j
    unfold texEpochLaneGuideRead
    rw [fields.2.1]
  · unfold texEpochLaneGuideOldView
    rw [fields.2.1,fields.2.2]

end TwoTapes.Physical.Preparation
