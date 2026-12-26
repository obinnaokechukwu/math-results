module
public import WindowUnaryConsumedCore
public import WindowUnaryStationarySlotPayloadCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The existing selected outer A endpoint plane is one literal
Fin2 stationary-slot payload on the already chosen physical A
word. Keep the actual old A count projection, and when seeding A
reinsert the identical outer endpoint payload. Every B projection,
operation and field is the same actual U, definitionally. No extra
plane or alternative B encoding is installed. -/
def texActualOuterASelectedCountCodecMaterial {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) : UnaryCountCodec (2*a) b pa pb where
  keepA := fun w=>U.keepA (stationarySlotOld (by decide : 0<2) w)
  keepB := U.keepB
  token := U.token
  first := U.first
  last := U.last
  consumed := U.consumed
  putCount := U.putCount
  countRead := U.countRead
  countKeep := U.countKeep
  singleA := fun w=>stationarySlotWord (stationarySlotPayload (by decide : 0<2) w)
    (U.singleA (stationarySlotOld (by decide : 0<2) w))
  singleB := U.singleB
  seedKeepA := by
    intro w
    rw [stationarySlotOld_word]
    exact U.seedKeepA _
  seedKeepB := U.seedKeepB
  seedCount := U.seedCount

theorem texActualOuterASelectedCountCodecFieldsMaterial {a b pa pb : Nat}
    (U : UnaryCountCodec a b pa pb) (x : Fin (2*a)) (y : Fin b) (bit : Bool) :
    let V:=texActualOuterASelectedCountCodecMaterial U
    V.keepA x=U.keepA (stationarySlotOld (by decide : 0<2) x) ∧
    stationarySlotOld (by decide : 0<2) (V.singleA x)=U.singleA (stationarySlotOld (by decide : 0<2) x) ∧
    stationarySlotPayload (by decide : 0<2) (V.singleA x)=stationarySlotPayload (by decide : 0<2) x ∧
    V.keepB y=U.keepB y ∧ V.putCount y bit=U.putCount y bit ∧ V.singleB y=U.singleB y :=
  ⟨rfl,stationarySlotOld_word _ _ _,stationarySlotPayload_word _ _ _,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation
