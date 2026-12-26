module
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial
public import WindowTexOriginalActualMovingReturnReadbackTable

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal K-subpass navigation painter preserves any actual
observer proved invariant under its real selected put; its B writes
echo. This includes boundary and terminal rows. -/
theorem texActualLateNavPaintRowCustodyMaterial {a b raw : Nat}
    (K : Nat) (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool)
    (Aobs : Fin a→Fin raw) (held : ∀ x l h,Aobs (put x l h)=Aobs x) :
    ∀ q x y,Aobs (texSlotKNavTable K put lo hi q x y).writeA=Aobs x ∧
      (texSlotKNavTable K put lo hi q x y).writeB=y := by
  intro q x y
  unfold texSlotKNavTable
  split
  · change Aobs (put x _ _)=Aobs x ∧ y=y
    exact ⟨held _ _ _,rfl⟩
  · exact ⟨rfl,rfl⟩

/-- Actual selected nonfirst range3 repaint: whole author and short
author change only their respective packed scratch rulers, preserving
the actual permanent A datum; all B rows echo. All literal rows of
this very original table are covered, not merely terminal fields. -/
theorem texActualLateRangeThreeRepaintRowCustodyMaterial {K p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (loB hiB : Fin b→Bool) :
    let L:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ q x y,Aobs (L q x y).writeA=Aobs x ∧ (L q x y).writeB=y := by
  intro L Aobs
  have whole : ∀ x l h,Aobs (texActualMovingReturnWholeReauthorPutMaterial h0 hN hw ha hA hp false x l h)=Aobs x :=
    fun x l h=>(texActualMovingReturnWholeReauthorPutFieldsMaterial h0 hN hw ha hA hp false x l h).1
  have short : ∀ x l h,Aobs (texActualMovingNextSlotShortPutMaterial hw ha hA hp x l h)=Aobs x := by
    intro x l h
    exact congrArg (consumedPackedKeepB h0) (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp x l h).1
  have rewind (low : Fin (TexActualSuccessShiftA p a)→Bool) : ∀ (q:Fin 2) x (y:Fin b),
      Aobs (texOriginalWritebackParkedALeftTable low q x y).writeA=Aobs x ∧
        id (texOriginalWritebackParkedALeftTable low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have forward : ∀ (q:Fin 2) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b),
      Aobs (texOriginalRetainedSeekParentRight hiB q x y).writeA=Aobs x ∧
        id (texOriginalRetainedSeekParentRight hiB q x y).writeB=id y := by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  have retreat : ∀ (q:Fin 3) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b),
      Aobs (texOriginalLateDirectTwoPaidBackToShortHigh q x y).writeA=Aobs x ∧
        id (texOriginalLateDirectTwoPaidBackToShortHigh q x y).writeB=id y := by
    intro q x y
    unfold texOriginalLateDirectTwoPaidBackToShortHigh
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have enter : ∀ (q:Fin 3) (x:Fin (TexActualSuccessShiftA p a)) (y:Fin b),
      Aobs (texParentTwoStepBIngress q x y).writeA=Aobs x ∧
        id (texParentTwoStepBIngress q x y).writeB=id y := by
    intro q x y
    unfold texParentTwoStepBIngress
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  unfold L texOriginalActualMovingRepaintTable
  apply texActualLateBranchSpliceWriteCustodyMaterial (n:=3+(K+11)) (m:=3) _ _ _ _ Aobs id
  · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=3) (m:=K+11) _ _ _ _ Aobs id
    · exact retreat
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=K+5) (m:=6) _ _ _ _ Aobs id
      · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=K+1) (m:=4) _ _ _ _ Aobs id
        · exact texActualLateNavPaintRowCustodyMaterial K _ loB hiB Aobs whole
        · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ Aobs id (rewind _) forward
      · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=4) _ _ _ _ Aobs id
        · exact texActualLateNavPaintRowCustodyMaterial 1 _ loB hiB Aobs short
        · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ Aobs id (rewind _) forward
  · exact enter

end TwoTapes.Physical.Preparation
