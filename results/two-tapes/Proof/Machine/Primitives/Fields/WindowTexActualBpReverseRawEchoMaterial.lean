module
public import WindowTexRefinedActualReverseExpandedPlacement
public import WindowTexOriginalFixedGuidePlaneOldRun
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private def texActualBpRawEcho {q a b : Nat} (T : Table q a b) : Prop :=
  ∀ q x y,(T q x y).writeB=y

private theorem texActualBpRawEchoSplice {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (left : texActualBpRawEcho T) (right : texActualBpRawEcho U) :
    texActualBpRawEcho (phaseSpliceTable T U gate launch) := by
  intro i x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact right launch x y
    · exact left ⟨i.val,by assumption⟩ x y
  · dsimp only
    exact right ⟨i.val-n,by have bound:=i.isLt; omega⟩ x y

private theorem texActualBpRawEchoDrive {a b : Nat}
    (mark : Fin a→Bool) (ma mb : Motion) (advance : Bool) :
    texActualBpRawEcho (signedRulerDriveTable (b:=b) mark ma mb advance) := by
  intro q x y
  unfold signedRulerDriveTable
  repeat' first | exact rfl | split

private theorem texActualBpRawEchoPair {a b : Nat}
    (lo hi : Fin a→Bool) (advance : Bool) :
    texActualBpRawEcho (signedRulerSweepPair (b:=b) lo hi .left .stay advance false) := by
  unfold signedRulerSweepPair
  exact texActualBpRawEchoSplice _ _ _ _
    (texActualBpRawEchoDrive hi .right .left advance)
    (texActualBpRawEchoDrive lo .left .stay false)

private theorem texActualBpRawEchoPairs {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    texActualBpRawEcho (texRefinedFixedBackwardPairs (b:=b) lo hi n) := by
  induction n with
  | zero => exact texActualBpRawEchoPair lo hi true
  | succ n ih =>
    unfold texRefinedFixedBackwardPairs
    exact texActualBpRawEchoSplice _ _ _ _ ih (texActualBpRawEchoPair lo hi true)

private theorem texActualBpRawEchoLocal {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    texActualBpRawEcho (texRefinedFixedBackwardLocalBank (b:=b) lo hi n) := by
  cases n with
  | zero => exact texActualBpRawEchoPair lo hi false
  | succ n =>
    unfold texRefinedFixedBackwardLocalBank
    exact texActualBpRawEchoSplice _ _ _ _
      (texActualBpRawEchoPairs lo hi n) (texActualBpRawEchoPair lo hi false)

/-- Every row of the actual expanded reverse placement echoes the
entire scanned B word. This is the literal finite row calculation,
not implied merely by independence of state and head actions. -/
theorem texActualBpReverseExpandedRawEchoMaterial {a b : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    ∀ q x y,
      (texRefinedActualReverseExpandedPlacement (b:=b) n longLo longHi shortLo shortHi q x y).writeB=y := by
  unfold texRefinedActualReverseExpandedPlacement
  exact texActualBpRawEchoSplice _ _ _ _
    (texActualBpRawEchoLocal shortLo shortHi (n+1)) (texActualBpRawEchoPairs longLo longHi 3)

/-- Lifting the same raw echo to the literal fixed guide plane
still echoes the complete scanned carrier, including all outer
payloads. -/
theorem texActualBpReverseGuidedRawEchoMaterial {a b r : Nat}
    (gr : 0<r) (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    ∀ q x y,(texOriginalFixedGuidePlaneOldTable gr
      (texRefinedActualReverseExpandedPlacement (b:=b) n longLo longHi shortLo shortHi) q x y).writeB=y := by
  intro q x y
  change stationarySlotWord (stationarySlotPayload gr y)
    ((texRefinedActualReverseExpandedPlacement n longLo longHi shortLo shortHi
      q x (stationarySlotOld gr y)).writeB)=y
  rw [texActualBpReverseExpandedRawEchoMaterial]
  exact (texEpochActualSlotSplit gr).symm_apply_apply y

end TwoTapes.Physical.Preparation
