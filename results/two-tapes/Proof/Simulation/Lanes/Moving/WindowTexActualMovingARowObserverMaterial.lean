module
public import WindowTexActualFixedLanePrefixMeasuredMaterial
public import WindowTexActualMovingPadTwoTerminalsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Every actual finite row preserves the given physical A
observer. This is a structural row property, not a stipulated
invariant of any particular execution. -/
def TexActualARowObserverMaterial {q a b : Nat} {V : Type}
    (T : Table q a b) (observe : Fin a → V) : Prop :=
  ∀ q x y,observe (T q x y).writeA=observe x

theorem texActualARowObserverRunMaterial {q a b : Nat} {V : Type}
    (T : Table q a b) (obs : Fin a → V) (rows : TexActualARowObserverMaterial T obs)
    (c : Configuration q a b) : ∀ t z,obs ((run T c t).tapeA z)=obs (c.tapeA z) := by
  intro t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let v:=run T c t
    change obs (overwrite v.tapeA v.headA (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeA z)=_
    by_cases same : z=v.headA
    · rw [same,overwrite,ite_eq_left rfl]
      exact (rows v.state (v.tapeA v.headA) (v.tapeB v.headB )).trans (ih v.headA)
    · rw [overwrite,ite_eq_right same]
      exact ih z

theorem texActualARowObserverSpliceMaterial {n m a b : Nat} {V : Type}
    (old : Table n a b) (next : Table m a b) (handoff : Fin n) (launch : Fin m)
    (obs : Fin a → V) (oldHeld : TexActualARowObserverMaterial old obs)
    (nextHeld : TexActualARowObserverMaterial next obs) :
    TexActualARowObserverMaterial (phaseSpliceTable old next handoff launch) obs := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · exact nextHeld launch x y
    · exact oldHeld _ x y
  · exact nextHeld _ x y

theorem texActualARowObserverTwinSpliceMaterial {n m a b : Nat} {V : Type}
    (old : Table n a b) (next : Table m a b) (g₁ g₂ : Fin n) (launch : Fin m)
    (obs : Fin a → V) (oldHeld : TexActualARowObserverMaterial old obs)
    (nextHeld : TexActualARowObserverMaterial next obs) :
    TexActualARowObserverMaterial (texActualEitherTerminalSpliceMaterial old next g₁ g₂ launch) obs := by
  intro q x y
  unfold texActualEitherTerminalSpliceMaterial
  split
  · dsimp only
    split
    · exact nextHeld launch x y
    · exact oldHeld _ x y
  · exact nextHeld _ x y

theorem texActualARowObserverPadTwoMaterial {n N a b : Nat} {V : Type}
    (bound : n+2≤N) (P Q : Fin n) (raw : Table n a b) (obs : Fin a → V)
    (held : TexActualARowObserverMaterial raw obs) :
    TexActualARowObserverMaterial (texOriginalPadTwoTable bound P Q raw) obs := by
  intro q x y
  unfold texOriginalPadTwoTable
  split
  · dsimp only
    split
    · rfl
    · exact held _ x y
  · rfl

theorem texActualARowObserverFixedPrefixMaterial {k q a b : Nat} {V : Type}
    (banks : Fin k → Table q a b) (g₁ g₂ launch : Fin q) (obs : Fin a → V)
    (held : ∀ l,TexActualARowObserverMaterial (banks l) obs) :
    ∀ (n : Nat) (hn : n<k),TexActualARowObserverMaterial
      (texActualFixedLanePrefixTableMaterial banks g₁ g₂ launch n hn) obs := by
  intro n hn
  induction n with
  | zero =>
    intro i x y
    unfold texActualFixedLanePrefixTableMaterial
    exact held ⟨0,hn⟩ _ x y
  | succ n ih =>
    rw [texActualFixedLanePrefixTableMaterial]
    exact texActualARowObserverTwinSpliceMaterial _ _ _ _ _ obs (ih (Nat.lt_trans (Nat.lt_succ_self n) hn)) (held ⟨n+1,hn⟩)

end TwoTapes.Physical.Preparation
