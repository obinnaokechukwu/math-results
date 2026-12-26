module
public import WindowTexOriginalSharedRecordPut
public import WindowUnaryBFieldProtectedLift
public import WindowUnaryStationaryNestedDeposit

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Install the actual original nested deposit on the already fixed
shared carrier. The three lifts are installed once, not per child and
not on the output carrier. All later child anchors use this same table. -/
def texOriginalSharedNestedDepositTable {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) :
    Table 2 (2*(p*h)) (TexOriginalSharedFrameB p b) :=
  packedBFieldLiftTable
    (packedBFieldLiftTable (packedBFieldLiftTable (stationaryNestedDepositTable hp) hd) hh) hr

/-- Exact every-tick physical deposit projection. The raw paid chart,
terminal, record writes and visits transfer from the literal original
nested deposit by this equality; the opcode and each header plane are
separately proved whole-tape invariants, not inferred from projection. -/
theorem texOriginalSharedNestedDepositRun {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (seed : Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b)) (t : Nat) :
    let raw : Table 2 (2*(p*h)) (2*(p*(UnitRulerB b))) := stationaryNestedDepositTable hp
    let T := texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr
    let R := run T seed t
    let c2 := packedBFieldProject hr seed
    let c1 := packedBFieldProject hh c2
    packedBFieldProject hd (packedBFieldProject hh (packedBFieldProject hr R)) =
        run raw (packedBFieldProject hd c1) t ∧
    (∀ z, unitRulerBits (R.tapeB z)=unitRulerBits (seed.tapeB z)) ∧
    (∀ z, unitRulerBits ((packedBFieldProject hr R).tapeB z)=unitRulerBits (c2.tapeB z)) ∧
    (∀ z, unitRulerBits ((packedBFieldProject hh (packedBFieldProject hr R)).tapeB z)=
      unitRulerBits (c1.tapeB z)) := by
  intro raw T R c2 c1
  let T1 := packedBFieldLiftTable raw hd
  let T2 := packedBFieldLiftTable T1 hh
  have e3 : packedBFieldProject hr R=run T2 c2 t :=
    packedBFieldLiftRun T2 hr seed t
  have e2 : packedBFieldProject hh (run T2 c2 t)=run T1 c1 t :=
    packedBFieldLiftRun T1 hh c2 t
  have e1 : packedBFieldProject hd (run T1 c1 t)=run raw (packedBFieldProject hd c1) t :=
    packedBFieldLiftRun raw hd c1 t
  refine ⟨?_,?_,?_,?_⟩
  · rw [e3,e2,e1]
  · intro z
    exact packedBFieldLiftTags T2 hr seed t z
  · intro z
    rw [e3]
    exact packedBFieldLiftTags T1 hh c2 t z
  · intro z
    rw [e3,e2]
    exact packedBFieldLiftTags raw hd c1 t z

end TwoTapes.Physical.Preparation
