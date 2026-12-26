module
public import WindowTexActualDetectorRepaintCustodyCore
public import WindowTexActualFixedExpandedLocalPlacement

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texRepaintSpliceRowCustody {a b n m : Nat} {Obs : Type}
    (observe : Fin a→Obs) (old : Table n a b) (next : Table m a b)
    (handoff : Fin n) (launch : Fin m)
    (oldSafe : TexRepaintRowCustody observe old)
    (newSafe : TexRepaintRowCustody observe next) :
    TexRepaintRowCustody observe (phaseSpliceTable old next handoff launch) := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact newSafe _ _ _
    · exact oldSafe _ _ _
  · exact newSafe _ _ _

theorem texActualSignedDriveEcho {a b : Nat} (mark : Fin a→Bool)
    (ma mb : Motion) (advance : Bool) :
    TexRepaintRowCustody (fun w : Fin a=>w) (signedRulerDriveTable (b:=b) mark ma mb advance) := by
  intro q x y
  unfold signedRulerDriveTable
  split
  · split
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem texActualSignedPairEcho {a b : Nat} (lo hi : Fin a→Bool)
    (b1 b2 : Motion) (last1 last2 : Bool) :
    TexRepaintRowCustody (fun w : Fin a=>w) (signedRulerSweepPair (b:=b) lo hi b1 b2 last1 last2) := by
  unfold signedRulerSweepPair
  apply texRepaintSpliceRowCustody
  · exact texActualSignedDriveEcho hi .right b1 last1
  · exact texActualSignedDriveEcho lo .left b2 last2

end TwoTapes.Physical.Preparation
