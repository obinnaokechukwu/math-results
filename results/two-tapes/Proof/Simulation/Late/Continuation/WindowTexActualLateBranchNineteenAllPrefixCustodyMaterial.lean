module
public import WindowTexOriginalFailedSuffixBoundedCountCycleMeasured
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Field projections held by each actual physical row; the conservative
splice only retags the next state, never the two scanned writes. -/
theorem texActualLateBranchSpliceWriteCustodyMaterial {n m a b : Nat} {α β : Type}
    (old : Table n a b) (next : Table m a b) (handoff : Fin n) (launch : Fin m)
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (oldHeld : ∀ q x y,Aobs (old q x y).writeA=Aobs x ∧ Bobs (old q x y).writeB=Bobs y)
    (nextHeld : ∀ q x y,Aobs (next q x y).writeA=Aobs x ∧ Bobs (next q x y).writeB=Bobs y) :
    ∀ q x y,Aobs (phaseSpliceTable old next handoff launch q x y).writeA=Aobs x ∧
      Bobs (phaseSpliceTable old next handoff launch q x y).writeB=Bobs y := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact nextHeld launch x y
    · exact oldHeld _ x y
  · exact nextHeld _ x y

/-- Literal original branch19: all A writes echo, and the only
possible B mutation is the actual counter digit, whose independently
verified lens keeps the whole old word. This covers every row of the
fixed local table (not just its reached terminal configuration). -/
theorem texActualLateBranchNineteenRowCustodyMaterial {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA : Fin a→Bool) (homeB : Fin raw→Bool) :
    ∀ q x y,(texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB q x y).writeA=x ∧
      F.oldWord (texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB q x y).writeB=F.oldWord y := by
  have near : ∀ (q : Fin 2) (x : Fin a) (y : Fin b),
      id (texOriginalRetainedSeekParentRight guide q x y).writeA=id x ∧
      F.oldWord (texOriginalRetainedSeekParentRight guide q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  have leave : ∀ (q : Fin 2) (x : Fin a) (y : Fin b),
      id (texOriginalRetainedLeaveRightGuide q x y).writeA=id x ∧
      F.oldWord (texOriginalRetainedLeaveRightGuide q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texOriginalRetainedLeaveRightGuide
    split <;> exact ⟨rfl,rfl⟩
  have seekB (g : Fin b→Bool) : ∀ (q : Fin 2) (x : Fin a) (y : Fin b),
      id (texOriginalWritebackParkedBLeftTable g q x y).writeA=id x ∧
      F.oldWord (texOriginalWritebackParkedBLeftTable g q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have nextA : ∀ (q : Fin 3) (x : Fin a) (y : Fin b),
      id (texOriginalResumeNextSlotLowTable low q x y).writeA=id x ∧
      F.oldWord (texOriginalResumeNextSlotLowTable low q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texOriginalResumeNextSlotLowTable
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have seekA : ∀ (q : Fin 2) (x : Fin a) (y : Fin b),
      id (texOriginalWritebackParkedALeftTable homeA q x y).writeA=id x ∧
      F.oldWord (texOriginalWritebackParkedALeftTable homeA q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have counter : ∀ (q : Fin 6) (x : Fin a) (y : Fin b),
      id (texSlotCounterAdvanceTable F q x y).writeA=id x ∧
      F.oldWord (texSlotCounterAdvanceTable F q x y).writeB=F.oldWord y := by
    intro q x y
    unfold texSlotCounterAdvanceTable
    split
    · exact ⟨rfl,F.oldPut _ _⟩
    · split <;> exact ⟨rfl,rfl⟩
  unfold texOriginalFailedSuffixBoundedCountCycle
  apply texActualLateBranchSpliceWriteCustodyMaterial (n:=15) (m:=4) _ _ _ _ id F.oldWord
  · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=12) (m:=3) _ _ _ _ id F.oldWord
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=6) (m:=6) _ _ _ _ id F.oldWord
      · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=4) _ _ _ _ id F.oldWord
        · exact near
        · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ id F.oldWord leave (seekB F.lo)
      · exact counter
    · exact nextA
  · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ id F.oldWord seekA (seekB (fun w=>homeB (F.oldWord w)))

/-- Every actual local branch19 paid prefix holds the whole A tape
and the B old word at all integer cells. No inference from final
endpoint custody or visited ranges. -/
theorem texActualLateBranchNineteenAllPrefixCustodyMaterial {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA : Fin a→Bool) (homeB : Fin raw→Bool)
    (seed : Configuration 19 a b) :
    let T:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    ∀ t,(run T seed t).tapeA=seed.tapeA ∧
      ∀ z,F.oldWord ((run T seed t).tapeB z)=F.oldWord (seed.tapeB z) := by
  intro T t
  induction t with
  | zero => exact ⟨rfl,fun _=>rfl⟩
  | succ t ih =>
    let y:=run T seed t
    have row:=texActualLateBranchNineteenRowCustodyMaterial F guide low homeA homeB y.state (y.tapeA y.headA) (y.tapeB y.headB)
    have rowA : (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeA=y.tapeA y.headA := row.1
    have rowB : F.oldWord ((T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeB)=F.oldWord (y.tapeB y.headB) := row.2
    constructor
    · funext z
      change overwrite y.tapeA y.headA (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeA z=seed.tapeA z
      rw [rowA]
      by_cases hit : z=y.headA
      · rw [overwrite,ite_eq_left hit,hit]
        exact congrFun ih.1 y.headA
      · rw [overwrite,ite_eq_right hit]
        exact congrFun ih.1 z
    · intro z
      change F.oldWord (overwrite y.tapeB y.headB (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeB z)=F.oldWord (seed.tapeB z)
      by_cases hit : z=y.headB
      · rw [overwrite,ite_eq_left hit,rowB,hit]
        exact ih.2 y.headB
      · rw [overwrite,ite_eq_right hit]
        exact ih.2 z

end TwoTapes.Physical.Preparation
