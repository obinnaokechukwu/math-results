module
public import WindowTexActualR6LateRangeThreeAtReachedReturnMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual returned-slot repaint is a genuine range3 physical run.
At every proper paid prefix the actual measured local firstness
excludes its terminal, and the remaining literal range3 modes are
disjoint from the original returned mode. -/
theorem texActualR6LateRangeThreeProperReturnAvoidanceMaterial {qcore Q p a b raw k g uUnit vUnit:Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB guide:Fin b→Bool) (F:TexSlotCounterLens b raw)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin raw→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b)
    (zero returned:Fin Q)
    (liftInj:Function.Injective lift)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial qcore W 3 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (reached:Configuration Q (TexActualSuccessShiftA p a) b)
    (atMode:reached.state=lift (texActualR6MovingRangeSubModeMaterial qcore W 3 0
      (texActualR6LateReturnRepaintRoomMaterial W) (0:Fin (3+(W.slotFactor+11)+3))))
    (Bc B0:Int) (m:Nat) (kp:0<W.slotFactor) (mp:0<m)
    (atBc:reached.headB=Bc) (alignment:B0+Int.ofNat (m-1)=Bc-2)
    (ruler:∀ i<m,let w:=reached.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB writesA:Int→Prop)
    (leaseA:∀ i<W.slotFactor*m,ownsA (reached.headA+Int.ofNat i) ∧ writesA (reached.headA+Int.ofNat i))
    (leaseB:∀ i<m,ownsB (B0+Int.ofNat i)) (cross:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let c:=phaseSpliceView (0:Fin 3) reached
    let K:=W.slotFactor
    let _L:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let _localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
    let paid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let _out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
      (texActualR6LateReturnRepaintExitMaterial qcore W) i)
    ∀ t<paid,(run S reached t).state≠lift (texActualR6ReturnedModeMaterial qcore W) := by
  intro c K L localSeed paid out
  have measured:=texActualR6LateRangeThreeAtReachedReturnMaterial W hk C h0 hN hw ha hA hp loB hiB guide F
    low homeA stop homeB rest lift S zero returned nonzero covered reached atMode Bc B0 m kp mp atBc alignment ruler
    ownsA ownsB writesA leaseA leaseB cross launch workHigh unit fixed source coins ordinal coin cursor latch
  have physical:=texOriginalParentActuallyReauthorsReturnedSlot (K:=K) h0 hN hw ha hA hp false loB hiB c rfl Bc B0 m
    kp mp atBc alignment ruler ownsA ownsB writesA leaseA leaseB cross
  intro t ht
  have replay:run S reached t=texActualMovingRetagCfgMaterial out (run L localSeed t):=measured.2.1 t (Nat.le_of_lt ht)
  rw [replay]
  have noExit:texActualR6LateReturnRepaintExitMaterial qcore W (run L localSeed t).state=none := by
    unfold texActualR6LateReturnRepaintExitMaterial
    exact ite_eq_right (physical.1 t ht)
  change lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
    (texActualR6LateReturnRepaintExitMaterial qcore W) (run L localSeed t).state)≠lift (texActualR6ReturnedModeMaterial qcore W)
  unfold texActualR6MovingRangeSubRetagMaterial
  rw [noExit]
  intro eq
  exact texActualR6CoreModesDisjointMaterial qcore W 3 19 (by decide)
    (texActualR6MovingRangeSubLocalMaterial W 3 0 (texActualR6LateReturnRepaintRoomMaterial W) (run L localSeed t).state)
    ⟨0,by change 0<1; decide⟩ (liftInj eq)

end TwoTapes.Physical.Preparation
