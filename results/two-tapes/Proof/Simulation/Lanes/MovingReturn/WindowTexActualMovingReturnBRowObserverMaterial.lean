module
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual finite row preserves the given physical B
observer. This is a structural row property, not a stipulated
invariant of any particular execution. -/
def TexActualBRowObserverMaterial {q a b : Nat} {V : Type}
    (T : Table q a b) (observe : Fin b → V) : Prop :=
  ∀ q x y,observe (T q x y).writeB=observe y

theorem texActualBRowObserverRunMaterial {q a b : Nat} {V : Type}
    (T : Table q a b) (obs : Fin b → V) (rows : TexActualBRowObserverMaterial T obs)
    (c : Configuration q a b) : ∀ t z,obs ((run T c t).tapeB z)=obs (c.tapeB z) := by
  intro t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let v:=run T c t
    change obs (overwrite v.tapeB v.headB (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB z)=_
    by_cases same : z=v.headB
    · rw [same,overwrite,ite_eq_left rfl]
      exact (rows v.state (v.tapeA v.headA) (v.tapeB v.headB)).trans (ih v.headB)
    · rw [overwrite,ite_eq_right same]
      exact ih z

theorem texActualBRowObserverSpliceMaterial {n m a b : Nat} {V : Type}
    (old : Table n a b) (next : Table m a b) (handoff : Fin n) (launch : Fin m)
    (obs : Fin b → V) (oldHeld : TexActualBRowObserverMaterial old obs)
    (nextHeld : TexActualBRowObserverMaterial next obs) :
    TexActualBRowObserverMaterial (phaseSpliceTable old next handoff launch) obs := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact nextHeld launch x y
    · exact oldHeld _ x y
  · exact nextHeld _ x y

theorem texActualBRowObserverTwinSpliceMaterial {n m a b : Nat} {V : Type}
    (old : Table n a b) (next : Table m a b) (g₁ g₂ : Fin n) (launch : Fin m)
    (obs : Fin b → V) (oldHeld : TexActualBRowObserverMaterial old obs)
    (nextHeld : TexActualBRowObserverMaterial next obs) :
    TexActualBRowObserverMaterial (texActualEitherTerminalSpliceMaterial old next g₁ g₂ launch) obs := by
  intro q x y
  unfold texActualEitherTerminalSpliceMaterial
  split
  · dsimp only
    split
    · exact nextHeld launch x y
    · exact oldHeld _ x y
  · exact nextHeld _ x y

theorem texActualBRowObserverPadTwoMaterial {n N a b : Nat} {V : Type}
    (bound : n+2≤N) (P Q : Fin n) (raw : Table n a b) (obs : Fin b → V)
    (held : TexActualBRowObserverMaterial raw obs) :
    TexActualBRowObserverMaterial (texOriginalPadTwoTable bound P Q raw) obs := by
  intro q x y
  unfold texOriginalPadTwoTable
  split
  · dsimp only
    split
    · rfl
    · exact held _ x y
  · rfl

theorem texActualBRowObserverFixedPrefixMaterial {k q a b : Nat} {V : Type}
    (banks : Fin k → Table q a b) (g₁ g₂ launch : Fin q) (obs : Fin b → V)
    (held : ∀ l,TexActualBRowObserverMaterial (banks l) obs) :
    ∀ (n : Nat) (hn : n<k),TexActualBRowObserverMaterial
      (texActualFixedLanePrefixTableMaterial banks g₁ g₂ launch n hn) obs := by
  intro n hn
  induction n with
  | zero =>
    intro i x y
    unfold texActualFixedLanePrefixTableMaterial
    exact held ⟨0,hn⟩ _ x y
  | succ n ih =>
    rw [texActualFixedLanePrefixTableMaterial]
    exact texActualBRowObserverTwinSpliceMaterial _ _ _ _ _ obs (ih (Nat.lt_trans (Nat.lt_succ_self n) hn)) (held ⟨n+1,hn⟩)

end TwoTapes.Physical.Preparation
