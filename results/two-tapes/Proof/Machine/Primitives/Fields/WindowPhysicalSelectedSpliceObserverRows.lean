module
public import WindowPhysicalConservativePhaseSplice
public import WindowPhysicalPhasePredicateSplice
public import WindowUnaryShortTwoRewind
public import WindowUnaryBHeaderExit
public import WindowUnaryRulerSingleCopyCore

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal phase-splice rows execute exactly a donor row, preserving
only its proved observers. The producing tick is not omitted. -/
theorem phaseSpliceObserverRows {n m a b X Y : Nat}
    (old : Table n a b) (next : Table m a b) (gate : Fin n) (launch : Fin m)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (oldRows : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (newRows : ∀ q x y,A (next q x y).writeA=A x ∧ B (next q x y).writeB=B y) :
    ∀ q x y,A (phaseSpliceTable old next gate launch q x y).writeA=A x ∧
      B (phaseSpliceTable old next gate launch q x y).writeB=B y := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact newRows _ _ _
    · exact oldRows _ _ _
  · exact newRows _ _ _

theorem phaseSpliceWhenObserverRows {n m a b X Y : Nat}
    (old : Table n a b) (next : Table m a b) (fires : Fin n→Prop) [DecidablePred fires]
    (launch : Fin m) (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (oldRows : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (newRows : ∀ q x y,A (next q x y).writeA=A x ∧ B (next q x y).writeB=B y) :
    ∀ q x y,A (phaseSpliceWhenTable old next fires launch q x y).writeA=A x ∧
      B (phaseSpliceWhenTable old next fires launch q x y).writeB=B y := by
  intro q x y
  unfold phaseSpliceWhenTable
  split
  · dsimp only
    split
    · exact newRows _ _ _
    · exact oldRows _ _ _
  · exact newRows _ _ _

theorem rulerSingleCopyProtectedRows {a b p : Nat}
    (D : RulerDoubleCodec a b p) (q : Fin 2) (x : Fin a) (y : Fin b) :
    let r:=rulerSingleCopyTable D q x y
    r.writeA=x ∧ D.keptB r.writeB=D.keptB y := by
  dsimp only
  unfold rulerSingleCopyTable
  split
  · dsimp only
    split
    · exact ⟨rfl,D.outKept _ _ _⟩
    · exact ⟨rfl,D.outKept _ _ _⟩
  · exact ⟨rfl,rfl⟩

theorem unaryShortTwoRewindObserverRows {a b X Y : Nat}
    (loA : Fin a→Bool) (loB : Fin b→Bool) (A : Fin a→Fin X) (B : Fin b→Fin Y) :
    ∀ q x y,A (unaryShortTwoRewindTable loA loB q x y).writeA=A x ∧
      B (unaryShortTwoRewindTable loA loB q x y).writeB=B y := by
  have seekRows (side : SeekSide) :
      ∀ q x y,A (taggedSeekTable side .reverse loA loB q x y).writeA=A x ∧
        B (taggedSeekTable side .reverse loA loB q x y).writeB=B y := by
    intro q x y
    unfold taggedSeekTable
    split
    · split
      · exact ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact phaseSpliceObserverRows _ _ (1:Fin 2) (0:Fin 2) A B (seekRows .a) (seekRows .b)

theorem unaryBHeaderExitObserverRows {a b X Y : Nat}
    (lastB : Fin b→Bool) (A : Fin a→Fin X) (B : Fin b→Fin Y) :
    ∀ q x y,A (unaryBHeaderExitTable lastB q x y).writeA=A x ∧
      B (unaryBHeaderExitTable lastB q x y).writeB=B y := by
  intro q x y
  unfold unaryBHeaderExitTable
  split
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
