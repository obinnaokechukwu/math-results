module
public import WindowTexActualLateRangeThreeRepaintRowCustodyMaterial
public import WindowTexActualLateCodeThreeSelectedBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact selected prepare15 and choice3 banks only clear/write
A scratch payload and its record edge. Native actual view fields
preserve the genuine deepest permanent A; every B row echoes. -/
theorem texActualLateCodeThreePrepareRowCustodyMaterial {p a b r k g raw : Nat}
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g) (filler:Fin p)
    (F:TexSlotCounterLens (r*TexOriginalSharedFrameB p b) raw)
    (shortLoB shortHiB:Fin raw→Bool) (oldHome:Fin (UnitRulerB b)→Bool) :
    let C:=texActualLateCodeThreeSelectedBanksMaterial hN hw ha hA hp hd hh hr gr E filler F shortLoB shortHiB oldHome
    let Aobs:=fun w=>consumedPackedKeepB h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)
    (∀ q x y,Aobs (C.prepared q x y).writeA=Aobs x ∧ (C.prepared q x y).writeB=y) ∧
    (∀ q x y,Aobs (C.choose q x y).writeA=Aobs x ∧ (C.choose q x y).writeB=y) := by
  intro C Aobs
  let A:=TexActualSuccessShiftA p a
  let B:=r*TexOriginalSharedFrameB p b
  let V:=texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp
  have factor (x y : Fin A) (held : stationaryTaggedSlotOld hp (V x)=stationaryTaggedSlotOld hp (V y)) : Aobs x=Aobs y := by
    have left:texActualLateCodeThreeOldNavMaterial hN hw ha hA (stationaryTaggedSlotOld hp (V x))=
        texActualMovingStageNavReadMaterial hN hw ha hA hp x :=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp x).1
    have right:texActualLateCodeThreeOldNavMaterial hN hw ha hA (stationaryTaggedSlotOld hp (V y))=
        texActualMovingStageNavReadMaterial hN hw ha hA hp y :=
      (texActualLateCodeThreeChosenAObserversMaterial hN hw ha hA hp y).1
    exact congrArg (consumedPackedKeepB h0) (left.symm.trans ((congrArg (texActualLateCodeThreeOldNavMaterial hN hw ha hA) held).trans right))
  let put:=texOriginalLateDirectActualResetPut (h:=TexActualDetectorDeepRawA a) hp filler
  let clear:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 0
  let mark:=texOriginalLateDirectActualRecordEdgePut (p:=p) (h:=TexActualDetectorDeepRawA a) 1
  have putHeld : ∀ x : Fin A,Aobs (put x)=Aobs x := by
    intro x
    exact factor _ _ (texOriginalLateDirectActualResetPutFields (h:=TexActualDetectorDeepRawA a) hp filler x).1
  have clearHeld : ∀ x : Fin A,Aobs (clear x)=Aobs x := by
    intro x
    exact factor _ _ (texOriginalLateDirectActualRecordEdgePutFields (h:=TexActualDetectorDeepRawA a) hp 0 x).1
  have markHeld : ∀ x : Fin A,Aobs (mark x)=Aobs x := by
    intro x
    exact factor _ _ (texOriginalLateDirectActualRecordEdgePutFields (h:=TexActualDetectorDeepRawA a) hp 1 x).1
  have wipe (high : Fin A→Bool) : ∀ (q:Fin 2) x (y:Fin B),
      Aobs (texReturnedSlotClearTable high put q x y).writeA=Aobs x ∧ id (texReturnedSlotClearTable high put q x y).writeB=id y := by
    intro q x y
    unfold texReturnedSlotClearTable
    split
    · exact ⟨putHeld x,rfl⟩
    · exact ⟨rfl,rfl⟩
  have rewind (low : Fin A→Bool) : ∀ (q:Fin 2) x (y:Fin B),
      Aobs (texOriginalWritebackParkedALeftTable low q x y).writeA=Aobs x ∧
        id (texOriginalWritebackParkedALeftTable low q x y).writeB=id y := by
    intro q x y
    unfold texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    split <;> exact ⟨rfl,rfl⟩
  have back : ∀ (q:Fin 3) (x:Fin A) (y:Fin B),
      Aobs (texOriginalLateDirectTwoPaidBackToShortHigh q x y).writeA=Aobs x ∧
        id (texOriginalLateDirectTwoPaidBackToShortHigh q x y).writeB=id y := by
    intro q x y
    unfold texOriginalLateDirectTwoPaidBackToShortHigh
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  have nav (lo hi : Fin B→Bool) : ∀ (q:Fin 5) (x:Fin A) (y:Fin B),
      Aobs (texSlotKNavTable 4 (fun x _ _=>clear x) lo hi q x y).writeA=Aobs x ∧
        id (texSlotKNavTable 4 (fun x _ _=>clear x) lo hi q x y).writeB=id y :=
    texActualLateNavPaintRowCustodyMaterial 4 _ lo hi Aobs (fun x _ _=>clearHeld x)
  have writeLast : ∀ (q:Fin 3) (x:Fin A) (y:Fin B),
      Aobs (texOriginalDirectFinishFreshRecordHigh mark q x y).writeA=Aobs x ∧
        id (texOriginalDirectFinishFreshRecordHigh mark q x y).writeB=id y := by
    intro q x y
    unfold texOriginalDirectFinishFreshRecordHigh
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨markHeld x,rfl⟩
      · exact ⟨rfl,rfl⟩
  constructor
  · unfold C texActualLateCodeThreeSelectedBanksMaterial texActualLateCodeThreeBanksMaterial
    apply texActualLateBranchSpliceWriteCustodyMaterial (n:=7) (m:=8) _ _ _ _ Aobs id
    · apply texActualLateBranchSpliceWriteCustodyMaterial (n:=4) (m:=3) _ _ _ _ Aobs id
      · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ Aobs id (wipe _) (rewind _)
      · exact back
    · exact texActualLateBranchSpliceWriteCustodyMaterial (n:=5) (m:=3) _ _ _ _ Aobs id (nav _ _) writeLast
  · intro q x y
    unfold C texActualLateCodeThreeSelectedBanksMaterial texActualLateCodeThreeBanksMaterial texOriginalLateDirectZeroChoice
    dsimp only
    split <;> exact ⟨rfl,rfl⟩

end TwoTapes.Physical.Preparation
