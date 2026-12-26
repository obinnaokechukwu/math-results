module
public import WindowPhysicalSelectedSpliceObserverRows
public import WindowTexActualExpandedPlacementPrimitiveBankMaterial
public import WindowTexOriginalRepeatableWidthInterpose
public import WindowTexFixedActualPreparedWidthRoundTripMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual signed guide scans echo both raw words on every physical
row, not only at their measured endpoints. -/
theorem signedRulerDriveObserverRows {a b X Y : Nat}
    (mark : Fin a→Bool) (moveA moveB : Motion) (advanceLast : Bool)
    (A : Fin a→Fin X) (B : Fin b→Fin Y) :
    ∀ q x y,A (signedRulerDriveTable mark moveA moveB advanceLast q x y).writeA=A x ∧
      B (signedRulerDriveTable mark moveA moveB advanceLast q x y).writeB=B y := by
  intro q x y
  unfold signedRulerDriveTable
  split
  · split
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem signedRulerSweepPairObserverRows {a b X Y : Nat}
    (low high : Fin a→Bool) (b₁ b₂ : Motion) (last₁ last₂ : Bool)
    (A : Fin a→Fin X) (B : Fin b→Fin Y) :
    ∀ q x y,A (signedRulerSweepPair low high b₁ b₂ last₁ last₂ q x y).writeA=A x ∧
      B (signedRulerSweepPair low high b₁ b₂ last₁ last₂ q x y).writeB=B y :=
  phaseSpliceObserverRows _ _ (1:Fin 2) (0:Fin 2) A B
    (signedRulerDriveObserverRows high .right b₁ last₁ A B)
    (signedRulerDriveObserverRows low .left b₂ last₂ A B)

theorem texActualPlacementAdvancingPairsObserverRows {a b X Y : Nat}
    (low high : Fin a→Bool) (A : Fin a→Fin X) (B : Fin b→Fin Y) (n : Nat) :
    ∀ q x y,A (texActualPlacementAdvancingPairsCandidate low high n q x y).writeA=A x ∧
      B (texActualPlacementAdvancingPairsCandidate low high n q x y).writeB=B y := by
  induction n with
  | zero =>
    exact signedRulerSweepPairObserverRows low high .right .stay true false A B
  | succ n ih =>
    exact phaseSpliceObserverRows _ _ _ (0:Fin 4) A B ih
      (signedRulerSweepPairObserverRows low high .right .stay true false A B)

theorem texActualPlacementShortPairsObserverRows {a b X Y : Nat}
    (low high : Fin a→Bool) (A : Fin a→Fin X) (B : Fin b→Fin Y) (n : Nat) :
    ∀ q x y,A (texActualPlacementShortPairsCandidate low high n q x y).writeA=A x ∧
      B (texActualPlacementShortPairsCandidate low high n q x y).writeB=B y := by
  cases n with
  | zero =>
    exact signedRulerSweepPairObserverRows low high .right .stay false false A B
  | succ n =>
    exact phaseSpliceObserverRows _ _ _ (0:Fin 4) A B
      (texActualPlacementAdvancingPairsObserverRows low high A B n)
      (signedRulerSweepPairObserverRows low high .right .stay false false A B)

theorem texActualExpandedPlacementPrimitiveObserverRows {a b X Y : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (A : Fin a→Fin X) (B : Fin b→Fin Y) :
    ∀ q x y,A (texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi q x y).writeA=A x ∧
      B (texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi q x y).writeB=B y := by
  have long:=texActualPlacementAdvancingPairsObserverRows longLo longHi A B 3
  have sep:=signedRulerDriveObserverRows (fun _ : Fin a=>true) .stay .right true A B
  have prior:=phaseSpliceObserverRows _ _ (15:Fin 16) (0:Fin 2) A B long sep
  exact phaseSpliceObserverRows _ _ (17:Fin 18) _ A B prior
    (texActualPlacementShortPairsObserverRows shortLo shortHi A B n)

/-- The selected original width insertion and return edit control only;
its actual width writer must separately preserve the chosen observer. -/
theorem texOriginalRepeatableWidthInterposeObserverRows {q p a b X Y : Nat}
    (old : Table q a b) (bank : Table p a b) (gate : Fin q) (launch done : Fin p)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (oldRows : ∀ q x y,A (old q x y).writeA=A x ∧ B (old q x y).writeB=B y)
    (newRows : ∀ q x y,A (bank q x y).writeA=A x ∧ B (bank q x y).writeB=B y) :
    ∀ q x y,A (texOriginalRepeatableWidthInterpose old bank gate launch done q x y).writeA=A x ∧
      B (texOriginalRepeatableWidthInterpose old bank gate launch done q x y).writeB=B y := by
  let W:=texOriginalRepeatableResumeDelegate old gate
  have wr : ∀ k x y,A (W k x y).writeA=A x ∧ B (W k x y).writeB=B y := by
    intro k x y
    exact oldRows (if small : k.val<q then ⟨k.val,small⟩ else gate) x y
  intro k x y
  have h:=phaseSpliceObserverRows W bank gate.castSucc launch A B wr newRows k x y
  unfold texOriginalRepeatableWidthInterpose texFixedReturningPhaseGraft
  dsimp only
  split
  · exact h
  · exact h

theorem texOriginalWidthStageObserverRows {a b X Y : Nat}
    (shortLast headerLast : Fin b→Bool) (put : Fin a→Bool→Bool→Fin a)
    (A : Fin a→Fin X) (B : Fin b→Fin Y)
    (held : ∀ x lo hi,A (put x lo hi)=A x) :
    ∀ q x y,A (texOriginalWidthStageWordRefinement shortLast headerLast put q x y).writeA=A x ∧
      B (texOriginalWidthStageWordRefinement shortLast headerLast put q x y).writeB=B y := by
  intro q x y
  unfold texOriginalWidthStageWordRefinement
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨held _ _ _,rfl⟩
    · exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
