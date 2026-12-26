module
public import WindowTexActualEpochAssignIncomingLaneMeasured
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One fixed actual cohort loop, independent of the number of
slots. The real last-child sentinel is tested at the slot
origin, before touching an incoming digit. An ordinary iteration
runs the literal selected assignment bank, reads through the
rest of the actual whole-slot ruler, and moves to its next origin.
The sentinel row stops without assigning the last child. -/
def texEpochIncomingCohortTable {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (prefRead cap slotHigh sentinel : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (filler : Fin g) (reverse : Bool) :
    Table 5 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)) :=
  fun q x y =>
    match q.val with
    | 0 => ⟨if sentinel x then 4 else 1,x,y,.stay,.stay⟩
    | 1 =>
      let row:=texEpochAssignIncomingLaneTable hp hd hh hr E lane gr prefRead cap filler reverse 0 x y
      ⟨if row.state=0 then 1 else 2,row.writeA,row.writeB,row.moveA,row.moveB⟩
    | 2 =>
      let row:=signedRulerDriveTable slotHigh .right .stay false 0 x y
      ⟨if row.state=0 then 2 else 3,row.writeA,row.writeB,row.moveA,row.moveB⟩
    | 3 => ⟨0,x,y,.right,.stay⟩
    | _ => ⟨q,x,y,.stay,.stay⟩

def texEpochCohortView {a b : Nat} (c : Configuration 5 a b) : Configuration 2 a b :=
  ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩

def texEpochCohortEmbed {a b : Nat} (c : Configuration 2 a b) (live stop : Fin 5) :
    Configuration 5 a b :=
  ⟨if c.state=0 then live else stop,c.tapeA,c.tapeB,c.headA,c.headB⟩

/-- Generic real run append law on the one original physical
table, used only to concatenate actual reached phases. -/
theorem texEpochCohortRunAppend {q a b : Nat} (T : Table q a b) (c : Configuration q a b) (u v : Nat) :
    run T (run T c u) v=run T c (u+v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (step T) ih


end TwoTapes.Physical.Preparation
