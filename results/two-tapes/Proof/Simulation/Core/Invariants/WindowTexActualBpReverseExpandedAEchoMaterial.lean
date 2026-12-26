module
public import WindowTexRefinedActualReverseExpandedPlacement
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private def texActualBpAEcho {q a b : Nat} (T : Table q a b) : Prop :=
  ∀ q x y,(T q x y).writeA=x

private theorem texActualBpAEchoSplice {n m a b : Nat}
    (T : Table n a b) (U : Table m a b) (gate : Fin n) (launch : Fin m)
    (left : texActualBpAEcho T) (right : texActualBpAEcho U) :
    texActualBpAEcho (phaseSpliceTable T U gate launch) := by
  intro i x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact right launch x y
    · exact left ⟨i.val,by assumption⟩ x y
  · dsimp only
    exact right ⟨i.val-n,by have bound:=i.isLt; omega⟩ x y

private theorem texActualBpAEchoDrive {a b : Nat}
    (mark : Fin a→Bool) (ma mb : Motion) (advance : Bool) :
    texActualBpAEcho (signedRulerDriveTable (b:=b) mark ma mb advance) := by
  intro q x y
  unfold signedRulerDriveTable
  split
  · split <;> rfl
  · rfl

private theorem texActualBpAEchoPair {a b : Nat}
    (lo hi : Fin a→Bool) (advance : Bool) :
    texActualBpAEcho (signedRulerSweepPair (b:=b) lo hi .left .stay advance false) := by
  unfold signedRulerSweepPair
  exact texActualBpAEchoSplice _ _ _ _
    (texActualBpAEchoDrive hi .right .left advance)
    (texActualBpAEchoDrive lo .left .stay false)

private theorem texActualBpAEchoPairs {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    texActualBpAEcho (texRefinedFixedBackwardPairs (b:=b) lo hi n) := by
  induction n with
  | zero => exact texActualBpAEchoPair lo hi true
  | succ n ih =>
    unfold texRefinedFixedBackwardPairs
    exact texActualBpAEchoSplice _ _ _ _ ih (texActualBpAEchoPair lo hi true)

private theorem texActualBpAEchoLocal {a b : Nat}
    (lo hi : Fin a→Bool) (n : Nat) :
    texActualBpAEcho (texRefinedFixedBackwardLocalBank (b:=b) lo hi n) := by
  cases n with
  | zero => exact texActualBpAEchoPair lo hi false
  | succ n =>
    unfold texRefinedFixedBackwardLocalBank
    exact texActualBpAEchoSplice _ _ _ _
      (texActualBpAEchoPairs lo hi n) (texActualBpAEchoPair lo hi false)

/-- Each genuine reverse expanded placement row echoes its scanned
A word. The proof is of the literal finite signed-ruler drive and
phase-splice rows, not an inference from a final tape equality. -/
theorem texActualBpReverseExpandedAEchoMaterial {a b : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    ∀ q x y,(texRefinedActualReverseExpandedPlacement (b:=b) n longLo longHi shortLo shortHi q x y).writeA=x := by
  unfold texRefinedActualReverseExpandedPlacement
  exact texActualBpAEchoSplice _ _ _ _
    (texActualBpAEchoLocal shortLo shortHi (n+1)) (texActualBpAEchoPairs longLo longHi 3)

end TwoTapes.Physical.Preparation
