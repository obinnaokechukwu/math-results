module
public import WindowUnaryConsumedCore
public import WindowUnaryStationarySlotPayloadCodec
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal original count decoder beneath the once-installed
outer recordLeft/laneGuide plane. Actual old count and seed
writes reinsert the very same physical outer metadata; no
recursive packing or cardinality-only word identification. -/
def texOriginalActualOuterGuideCountCodec {a b pa pb r : Nat}
    (U : UnaryCountCodec a b pa pb) (hg : 0<r) :
    UnaryCountCodec a (TexEpochRecordGuideSize r*b) pa pb where
  keepA := U.keepA
  keepB := fun w=>U.keepB (stationarySlotOld (texEpochRecordGuidePos hg) w)
  token := U.token
  first := U.first
  last := U.last
  consumed := fun w=>U.consumed (stationarySlotOld (texEpochRecordGuidePos hg) w)
  putCount := fun w bit=>stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w)
    (U.putCount (stationarySlotOld (texEpochRecordGuidePos hg) w) bit)
  countRead := by intro w bit; rw [stationarySlotOld_word]; exact U.countRead _ _
  countKeep := by intro w bit; rw [stationarySlotOld_word]; exact U.countKeep _ _
  singleA := U.singleA
  singleB := fun w=>stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w)
    (U.singleB (stationarySlotOld (texEpochRecordGuidePos hg) w))
  seedKeepA := U.seedKeepA
  seedKeepB := by intro w; rw [stationarySlotOld_word]; exact U.seedKeepB _
  seedCount := by intro w; rw [stationarySlotOld_word]; exact U.seedCount _

theorem texOriginalActualOuterGuideCountCodecFields {a b pa pb r : Nat}
    (U : UnaryCountCodec a b pa pb) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*b)) (bit : Bool) :
    let V:=texOriginalActualOuterGuideCountCodec U hg
    V.keepB w=U.keepB (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    stationarySlotOld (texEpochRecordGuidePos hg) (V.putCount w bit)=U.putCount (stationarySlotOld (texEpochRecordGuidePos hg) w) bit ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) (V.putCount w bit)=stationarySlotPayload (texEpochRecordGuidePos hg) w ∧
    stationarySlotOld (texEpochRecordGuidePos hg) (V.singleB w)=U.singleB (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    stationarySlotPayload (texEpochRecordGuidePos hg) (V.singleB w)=stationarySlotPayload (texEpochRecordGuidePos hg) w :=
  ⟨rfl,stationarySlotOld_word _ _ _,stationarySlotPayload_word _ _ _,stationarySlotOld_word _ _ _,stationarySlotPayload_word _ _ _⟩

theorem texOriginalActualOuterGuideCountHeader {a b pa pb r : Nat}
    (U : UnaryCountCodec a b pa pb) (hg : 0<r)
    (tape : Int→Fin (TexEpochRecordGuideSize r*b)) (B : Int) (s : Nat) :
    unaryCountHeader (texOriginalActualOuterGuideCountCodec U hg) tape B s ↔
    unaryCountHeader U (fun z=>stationarySlotOld (texEpochRecordGuidePos hg) (tape z)) B s := Iff.rfl

end TwoTapes.Physical.Preparation
