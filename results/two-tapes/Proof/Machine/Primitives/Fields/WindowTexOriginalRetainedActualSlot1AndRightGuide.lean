module
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- From the actual first nonemitted/edge-marking pose, park B and
recover real A1 first, then approach the actual Bc-1 right guide.
Both measured stages echo the marked stationary edge and records. -/
theorem texOriginalRetainedActualSlot1AndRightGuide {a b : Nat}
    (lowA : Fin a → Bool) (rightGuide : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (A1 maxA right : Int)
    (boundsA : A1≤c.headA ∧ c.headA≤maxA) (boundsB : c.headB≤right)
    (chartA : ∀ z,A1≤z → z≤maxA → lowA (c.tapeA z)=decide (z=A1))
    (chartB : ∀ z,c.headB≤z → z≤right → rightGuide (c.tapeB z)=decide (z=right))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ z,A1≤z → z≤maxA → ownsA z)
    (leaseB : ∀ z,c.headB≤z → z≤right → ownsB z) :
    let aTime := (c.headA-A1).toNat+1
    let bTime := (right-c.headB).toNat+1
    let T := phaseSpliceTable (texOriginalWritebackParkedALeftTable lowA)
      (texOriginalRetainedSeekParentRight rightGuide) (1 : Fin 2) (0 : Fin 2)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (aTime+bTime) (phaseSpliceNewMode 2 (1 : Fin 2))
      A1 right ownsA ownsB := by
  intro aTime bTime _T
  have pa := texOriginalWritebackActualParkedAHome lowA c entry A1 maxA boundsA.1 boundsA.2
    chartA ownsA ownsB (leaseB _ (Int.le_refl _) boundsB) leaseA
  let next : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,c.headB⟩
  have pb := texOriginalRetainedActualParentRight rightGuide next rfl right boundsB chartB ownsA ownsB
    (leaseA _ (Int.le_refl _) (boundsA.1.trans boundsA.2)) leaseB
  exact readOnlyBankAppend (texOriginalWritebackParkedALeftTable lowA)
    (texOriginalRetainedSeekParentRight rightGuide) c aTime bTime 1 0 1 A1 c.headB A1 right
    ownsA ownsB pa pb (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
