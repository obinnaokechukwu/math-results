module
public import WindowTexActualR6LateNextShortTableMaterial
public import WindowTexActualLateRangeThreeRepaintRowCustodyMaterial
public import WindowTexActualLateProjectedRowRunCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual ten-state late next-short painter changes only its
scratch short ruler, never the selected deepest permanent A or
any B word. Exact literal component row proof and native physical
short put factor. -/
theorem texActualLateNextShortPrefixRowsMaterial {p a b ar:Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB:Fin b→Bool) :
    let T:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ q x y,obs (T q x y).writeA=obs x ∧ (T q x y).writeB=y := by
  intro T obs
  let A:=TexActualSuccessShiftA p a
  have short : ∀ x l h,obs (texActualMovingNextSlotShortPutMaterial hw ha hA hp x l h)=obs x := by
    intro x l h
    exact congrArg (consumedPackedKeepB h0) (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp x l h).1
  have seek : ∀ q (x:Fin A) (y:Fin b),obs (texOriginalSiblingCounterHighSeek F.hi q x y).writeA=obs x ∧
      id (texOriginalSiblingCounterHighSeek F.hi q x y).writeB=id y := by
    intro q x y
    unfold texOriginalSiblingCounterHighSeek
    split <;> exact ⟨rfl,rfl⟩
  have back : ∀ q (x:Fin A) (y:Fin b),obs (texOriginalWritebackParkedBLeftTable F.lo q x y).writeA=obs x ∧
      id (texOriginalWritebackParkedBLeftTable F.lo q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have rewind (low:Fin A→Bool):∀ q x (y:Fin b),obs (texOriginalWritebackParkedALeftTable low q x y).writeA=obs x ∧
      id (texOriginalWritebackParkedALeftTable low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have forward : ∀ q (x:Fin A) (y:Fin b),obs (texOriginalRetainedSeekParentRight hiB q x y).writeA=obs x ∧
      id (texOriginalRetainedSeekParentRight hiB q x y).writeB=id y := by
    intro q x y
    unfold texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  unfold T texActualR6LateNextShortTableMaterial
  apply texActualLateBranchSpliceWriteCustodyMaterial (n:=8) (m:=2) _ _ _ _ obs id
  · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=6) _ _ _ _ obs id
    · exact seek
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=4) _ _ _ _ obs id
      · exact texActualLateNavPaintRowCustodyMaterial 1 _ loB hiB obs short
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ obs id (rewind _) forward
  · exact back

/-- Actual same fixed S reached next-short replay transports every
paid prefix's deepest A and full B echo. No assumed future state. -/
theorem texActualLateNextShortMountedPrefixFieldsMaterial {Q p a b ar:Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (F:TexSlotCounterLens b ar) (loB hiB:Fin b→Bool)
    (S:Table Q (TexActualSuccessShiftA p a) b) (mode:Fin 10→Fin Q)
    (localSeed:Configuration 10 (TexActualSuccessShiftA p a) b)
    (reached:Configuration Q (TexActualSuccessShiftA p a) b) (paid:Nat)
    (seam:reached=texActualMovingRetagCfgMaterial mode localSeed)
    (replay:∀ t≤paid,run S reached t=texActualMovingRetagCfgMaterial mode
      (run (texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB) localSeed t)) :
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ t≤paid,(∀ z,obs ((run S reached t).tapeA z)=obs (reached.tapeA z)) ∧
      (run S reached t).tapeB=reached.tapeB := by
  intro obs
  have held:=texActualLateProjectedMountedRunCustodyMaterial
    (texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB) S mode obs id
    (texActualLateNextShortPrefixRowsMaterial h0 hN hw ha hA hp F loB hiB) localSeed reached paid seam replay
  intro t ht
  exact ⟨(held t ht).1,funext (held t ht).2⟩

end TwoTapes.Physical.Preparation
