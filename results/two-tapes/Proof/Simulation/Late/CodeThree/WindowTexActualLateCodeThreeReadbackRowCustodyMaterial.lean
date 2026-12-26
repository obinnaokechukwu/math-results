module
public import WindowTexActualLateBranchNineteenAllPrefixCustodyMaterial
public import WindowTexActualLateCodeThreeSelectedBanksMaterial
public import WindowTexActualLateReadbackWritebackViewCustodyMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact actual writeback view's old word determines the
permanent datum below the selected slot navigation author. -/
theorem texActualLateCodeThreePermanentAOfWritebackOldMaterial {p a : Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (x y : Fin (TexActualSuccessShiftA p a)) :
    let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    stationaryTaggedSlotOld hp (V x)=stationaryTaggedSlotOld hp (V y) →
    consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp x)=
      consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp y) := by
  intro V held
  have left:texActualLateCodeThreeOldNavMaterial hN hw ha hA (stationaryTaggedSlotOld hp (V x))=
      texActualMovingStageNavReadMaterial hN hw ha hA hp x :=
    (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp x).1
  have right:texActualLateCodeThreeOldNavMaterial hN hw ha hA (stationaryTaggedSlotOld hp (V y))=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y :=
    (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp y).1
  exact congrArg (consumedPackedKeepB h0) (left.symm.trans ((congrArg (texActualLateCodeThreeOldNavMaterial hN hw ha hA) held).trans right))

/-- Actual compact readback row on the physical A/B carrier: the
literal new returned datum is written, the original old A field
is preserved by the native two-view readback word theorem, and
whole B is echoed. -/
theorem texActualLateCodeThreeCopyRowCustodyMaterial {p a b r : Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r) :
    let AV:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
    let T:=texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable AV
      (texOriginalLateDirectReadbackTable (h:=2*TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp hd hh hr))
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    ∀ q x y,Aobs (T q x y).writeA=Aobs x ∧ (T q x y).writeB=y := by
  intro AV T Aobs q x y
  have echo : stationarySlotWord (stationarySlotPayload gr y) (stationarySlotOld gr y)=y :=
    (texEpochActualSlotSplit gr).symm_apply_apply y
  unfold T texOriginalFixedGuidePlaneOldTable texOriginalDirectAViewTable texOriginalLateDirectReadbackTable
  dsimp only
  by_cases live : q=0
  · rw [ite_eq_left live]
    dsimp only
    let datum:=stationaryTaggedSlotData hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gr y))))
    have actual:=texActualLateReadbackWordCustodyMaterial (h:=TexActualDetectorDeepRawA a) hp x datum
    refine ⟨?_,echo⟩
    exact texActualLateCodeThreePermanentAOfWritebackOldMaterial h0 hN hw ha hA hp _ _ actual.1
  · rw [ite_eq_right live]
    dsimp only
    simp only [Equiv.symm_apply_apply]
    exact ⟨True.intro,echo⟩

/-- The same literal caller-skip splice executes either an echo
handoff or a genuine conservative row. -/
theorem texActualLateCallerSkipWriteCustodyMaterial {n m a b : Nat} {α β : Type}
    (old : Table n a b) (next : Table m a b) (handoff : Fin n) (launch : Fin m)
    (Aobs : Fin a→α) (Bobs : Fin b→β)
    (oldHeld : ∀ q x y,Aobs (old q x y).writeA=Aobs x ∧ Bobs (old q x y).writeB=Bobs y)
    (nextHeld : ∀ q x y,Aobs (next q x y).writeA=Aobs x ∧ Bobs (next q x y).writeB=Bobs y) :
    ∀ q x y,Aobs (texOriginalCallerSkipSplice old next handoff launch q x y).writeA=Aobs x ∧
      Bobs (texOriginalCallerSkipSplice old next handoff launch q x y).writeB=Bobs y := by
  intro q x y
  unfold texOriginalCallerSkipSplice
  split
  · exact ⟨rfl,rfl⟩
  · exact texActualLateBranchSpliceWriteCustodyMaterial old next handoff launch Aobs Bobs oldHeld nextHeld q x y

/-- All literal positive17/zero15 readback rows preserve genuine
permanent A and full B. The short child carrier is read and staged,
not re-elected; actual parent-header and caller skips are read-only. -/
theorem texActualLateCodeThreeReadbackRowCustodyMaterial {p a b r k g raw : Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ q x y,Aobs (C.positive q x y).writeA=Aobs x ∧ (C.positive q x y).writeB=y) ∧
    (∀ q x y,Aobs (C.zero q x y).writeA=Aobs x ∧ (C.zero q x y).writeB=y) := by
  intro C Aobs
  let A:=TexActualSuccessShiftA p a
  let B:=r*TexOriginalSharedFrameB p b
  have rewind (low : Fin A→Bool) : ∀ (q:Fin 2) x (y:Fin B),
      Aobs (texOriginalWritebackParkedALeftTable low q x y).writeA=Aobs x ∧
        id (texOriginalWritebackParkedALeftTable low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have enter : ∀ (q:Fin 3) (x:Fin A) (y:Fin B),
      Aobs (texParentTwoStepBIngress q x y).writeA=Aobs x ∧ id (texParentTwoStepBIngress q x y).writeB=id y := by
    intro q x y
    unfold texParentTwoStepBIngress
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have headExit (last : Fin B→Bool) : ∀ (q:Fin 2) (x:Fin A) (y:Fin B),
      Aobs (unaryBHeaderExitTable last q x y).writeA=Aobs x ∧ id (unaryBHeaderExitTable last q x y).writeB=id y := by
    intro q x y
    unfold unaryBHeaderExitTable
    split <;> exact ⟨rfl,rfl⟩
  have copy:=texActualLateCodeThreeCopyRowCustodyMaterial h0 hN hw ha hA hp hd hh hr gr
  have couple (low : Fin A→Bool) : ∀ (q:Fin 2) x (y:Fin B),
      Aobs (texOriginalLateDirectCoupledRewind low q x y).writeA=Aobs x ∧ id (texOriginalLateDirectCoupledRewind low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalLateDirectCoupledRewind
    split
    · split <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have childBack (first : Fin B→Bool) : ∀ (q:Fin 3) (x:Fin A) y,
      Aobs (texOriginalLateDirectChildHeaderBack first q x y).writeA=Aobs x ∧ id (texOriginalLateDirectChildHeaderBack first q x y).writeB=id y := by
    intro q x y
    unfold texOriginalLateDirectChildHeaderBack
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have parent (home last : Fin B→Bool) : ∀ (q:Fin 3) (x:Fin A) y,
      Aobs (texDirectSuffixStationaryInletTable home last q x y).writeA=Aobs x ∧ id (texDirectSuffixStationaryInletTable home last q x y).writeB=id y := by
    intro q x y
    unfold texDirectSuffixStationaryInletTable
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact headExit last 0 x y
      · exact ⟨rfl,rfl⟩
  constructor
  · unfold C texActualLateCodeThreeSelectedBanksMaterial texActualLateCodeThreeBanksMaterial
    apply texActualLateBranchSpliceWriteCustodyMaterial (n:=9) (m:=8) _ _ _ _ Aobs id
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=7) (m:=2) _ _ _ _ Aobs id
      · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=5) (m:=2) _ _ _ _ Aobs id
        · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=3) _ _ _ _ Aobs id (rewind _) enter
        · exact headExit _
      · exact copy
    · apply texActualLateCallerSkipWriteCustodyMaterial (n:=5) (m:=3) _ _ _ _ Aobs id
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=3) _ _ _ _ Aobs id (couple _) (childBack _)
      · exact parent _ _
  · unfold C texActualLateCodeThreeSelectedBanksMaterial texActualLateCodeThreeBanksMaterial
    apply texActualLateBranchSpliceWriteCustodyMaterial (n:=7) (m:=8) _ _ _ _ Aobs id
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=5) (m:=2) _ _ _ _ Aobs id
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=3) _ _ _ _ Aobs id (rewind _) enter
      · exact copy
    · apply texActualLateCallerSkipWriteCustodyMaterial (n:=5) (m:=3) _ _ _ _ Aobs id
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=3) _ _ _ _ Aobs id (couple _) (childBack _)
      · exact parent _ _

end TwoTapes.Physical.Preparation
