module

public import WindowUnaryStationarySlotPayloadCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The additional moving-guide overlay is chosen once as a
record-left digit plus the existing finite lane guide. Both
are physical low digits outside the original frame B word.
Neither is allocated at any later recursive entry. -/
abbrev TexEpochRecordGuideSize (g : Nat) := 2*g

theorem texEpochRecordGuidePos {g : Nat} (hg : 0<g) : 0<TexEpochRecordGuideSize g :=
  Nat.mul_pos (by decide) hg

def texEpochRecordGuideRead {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) : Fin g :=
  stationarySlotOld (by decide : 0<2)
    (stationarySlotPayload (texEpochRecordGuidePos hg) w)

def texEpochRecordLeftRead {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) : Bool :=
  decide (stationarySlotPayload (by decide : 0<2)
    (stationarySlotPayload (texEpochRecordGuidePos hg) w)=(1:Fin 2))

def texEpochRecordLeftPut {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) (f : Bool) :
    Fin (TexEpochRecordGuideSize g*b) :=
  stationarySlotWord (stationarySlotWord (if f then (1:Fin 2) else 0)
    (texEpochRecordGuideRead hg w)) (stationarySlotOld (texEpochRecordGuidePos hg) w)

theorem texEpochRecordLeftPutFields {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) (f : Bool) :
    let z := texEpochRecordLeftPut hg w f
    texEpochRecordLeftRead hg z=f ∧
    texEpochRecordGuideRead hg z=texEpochRecordGuideRead hg w ∧
    stationarySlotOld (texEpochRecordGuidePos hg) z=
      stationarySlotOld (texEpochRecordGuidePos hg) w := by
  intro z
  have payload : stationarySlotPayload (texEpochRecordGuidePos hg) z=
    stationarySlotWord (if f then (1:Fin 2) else 0) (texEpochRecordGuideRead hg w) :=
    stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
  refine ⟨?_,?_,stationarySlotOld_word (texEpochRecordGuidePos hg) _ _⟩
  · unfold texEpochRecordLeftRead
    rw [payload,stationarySlotPayload_word]
    cases f <;> decide
  · unfold texEpochRecordGuideRead
    rw [payload,stationarySlotOld_word]
    rfl

/-- Updating the active moving-lane guide is likewise a selective
physical write and cannot erase the separately authored record-left
bit or overwrite any original packed frame field. -/
def texEpochRecordGuidePut {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) (guide : Fin g) :
    Fin (TexEpochRecordGuideSize g*b) :=
  stationarySlotWord (stationarySlotWord
    (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload (texEpochRecordGuidePos hg) w))
    guide) (stationarySlotOld (texEpochRecordGuidePos hg) w)

theorem texEpochRecordGuidePutFields {g b : Nat} (hg : 0<g)
    (w : Fin (TexEpochRecordGuideSize g*b)) (guide : Fin g) :
    let z := texEpochRecordGuidePut hg w guide
    texEpochRecordGuideRead hg z=guide ∧
    texEpochRecordLeftRead hg z=texEpochRecordLeftRead hg w ∧
    stationarySlotOld (texEpochRecordGuidePos hg) z=
      stationarySlotOld (texEpochRecordGuidePos hg) w := by
  intro z
  have payload : stationarySlotPayload (texEpochRecordGuidePos hg) z=
    stationarySlotWord
      (stationarySlotPayload (by decide : 0<2) (stationarySlotPayload (texEpochRecordGuidePos hg) w))
      guide := stationarySlotPayload_word (texEpochRecordGuidePos hg) _ _
  refine ⟨?_,?_,stationarySlotOld_word (texEpochRecordGuidePos hg) _ _⟩
  · unfold texEpochRecordGuideRead
    rw [payload,stationarySlotOld_word]
  · unfold texEpochRecordLeftRead
    rw [payload,stationarySlotPayload_word]

end TwoTapes.Physical.Preparation
