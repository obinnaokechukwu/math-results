module
public import WindowTexActualFixedExpandedLocalPlacement
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- During the real expanded placement, all state/A/head decisions
come from the actual A ruler bits and the compiled stroke, never
the scanned B data. This property explicitly excludes B writes. -/
def TexRefinedPlacementBIndependent {q a b : Nat} (T : Table q a b) : Prop :=
  ∀ q x y z, let r:=T q x y; let w:=T q x z
    r.state=w.state ∧ r.writeA=w.writeA ∧ r.moveA=w.moveA ∧ r.moveB=w.moveB

theorem texRefinedPlacementIndependentSplice {q n a b : Nat}
    (T : Table q a b) (U : Table n a b)
    (gate : Fin q) (launch : Fin n)
    (hT : TexRefinedPlacementBIndependent T) (hU : TexRefinedPlacementBIndependent U) :
    TexRefinedPlacementBIndependent (phaseSpliceTable T U gate launch) := by
  intro i x y z
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · obtain ⟨s,w,ma,mb⟩ := hU launch x y z
      exact ⟨congrArg (phaseSpliceNewMode _) s,w,ma,mb⟩
    · obtain ⟨s,w,ma,mb⟩ := hT ⟨i.val,by assumption⟩ x y z
      exact ⟨congrArg (phaseSpliceOldMode _) s,w,ma,mb⟩
  · dsimp only
    obtain ⟨s,w,ma,mb⟩ := hU ⟨i.val-q,by have bound:=i.isLt; omega⟩ x y z
    exact ⟨congrArg (phaseSpliceNewMode _) s,w,ma,mb⟩

theorem texRefinedPlacementIndependentDrive {a b : Nat}
    (mark : Fin a→Bool) (ma mb : Motion) (advance : Bool) :
    TexRefinedPlacementBIndependent (signedRulerDriveTable (b:=b) mark ma mb advance) := by
  intro q x y z
  unfold signedRulerDriveTable
  repeat' first | exact ⟨rfl,rfl,rfl,rfl⟩ | split

theorem texRefinedPlacementIndependentPair {a b : Nat}
    (lo hi : Fin a→Bool) (advance : Bool) :
    TexRefinedPlacementBIndependent (signedRulerSweepPair (b:=b) lo hi .right .stay advance false) := by
  unfold signedRulerSweepPair
  exact texRefinedPlacementIndependentSplice _ _ _ _
    (texRefinedPlacementIndependentDrive hi .right .right advance)
    (texRefinedPlacementIndependentDrive lo .left .stay false)

theorem texRefinedPlacementIndependentForwardPairs {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    TexRefinedPlacementBIndependent (texFixedForwardPairs (b:=b) lo hi n) := by
  induction n with
  | zero => exact texRefinedPlacementIndependentPair lo hi true
  | succ n ih =>
    unfold texFixedForwardPairs
    exact texRefinedPlacementIndependentSplice _ _ _ _ ih (texRefinedPlacementIndependentPair lo hi true)

theorem texRefinedPlacementIndependentLocalBank {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    TexRefinedPlacementBIndependent (texFixedLocalPlacementBank (b:=b) lo hi n) := by
  cases n with
  | zero => exact texRefinedPlacementIndependentPair lo hi false
  | succ n =>
    unfold texFixedLocalPlacementBank
    exact texRefinedPlacementIndependentSplice _ _ _ _
      (texRefinedPlacementIndependentForwardPairs lo hi n) (texRefinedPlacementIndependentPair lo hi false)

/-- Actual expanded placement has only the real A ruler tests.
Four long stroke pairs, physical stationary exit and fixed short
pairs all select identical old state/A/head actions on any B word. -/
theorem texRefinedActualExpandedPlacementIndependent {a b : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    TexRefinedPlacementBIndependent (texFixedExpandedLocalPlacementTable (b:=b) n longLo longHi shortLo shortHi) := by
  unfold texFixedExpandedLocalPlacementTable
  dsimp only
  exact texRefinedPlacementIndependentSplice _ _ _ _
    (texRefinedPlacementIndependentSplice _ _ _ _
      (texRefinedPlacementIndependentForwardPairs longLo longHi 3)
      (texRefinedPlacementIndependentDrive (fun _=>true) .stay .right true))
    (texRefinedPlacementIndependentLocalBank shortLo shortHi n)

end TwoTapes.Physical.Preparation
