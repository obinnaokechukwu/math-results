module
public import WindowTexActualR6LateRangeThreeThroughCodeThreeMeasuredQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real at-reached code3 child return is the actual nonfirst
range3 repaint seed of the same fixed S. Its measured output
is the actual reset0 and all original selected painted fields
for the code3 prepare bank, with true quiet Work. -/
theorem texActualR6LateRangeThreeAtReachedReturnMaterial {qcore Q p a b raw k g uUnit vUnit:Nat}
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
    let L:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
    let paid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
      (texActualR6LateReturnRepaintExitMaterial qcore W) i)
    let seed:=reached
    let y:=run S seed paid
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
    (∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L localSeed t)) ∧
    y.state=lift (texActualR6LateReturnResetModeMaterial qcore W) ∧
    y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeB=c.tapeB ∧
    (∀ i<K*m,let w:=y.tapeA (c.headA+Int.ofNat i);
      rulerLowBit (unitRulerBits (nav w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (nav w))=decide (i+1=K*m) ∧ texSelectedAllocatorRawOrigin h0 (nav w)=false ∧
      rulerLowBit (short w)=decide (i=0) ∧ rulerHighBit (short w)=decide (i+1=m)) ∧
    (∀ z,consumedPackedKeepB h0 (nav (y.tapeA z))=consumedPackedKeepB h0 (nav (c.tapeA z))) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧ paid≤(2*K+8)*m := by
  intro c K L localSeed paid out seed y nav short P wrap Work
  have actual:=texActualR6LateRangeThreeThroughCodeThreeMeasuredQuietMaterial W hk C h0 hN hw ha hA hp loB hiB guide F
    low homeA stop homeB rest lift S zero returned nonzero covered c rfl Bc B0 m kp mp atBc alignment ruler
    ownsA ownsB writesA leaseA leaseB cross launch workHigh unit fixed source coins ordinal coin cursor latch
  have seam:texActualMovingRetagCfgMaterial out localSeed=reached := by
    have mode:out localSeed.state=reached.state := by
      rw [atMode]
      change out 0=_
      unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateReturnRepaintExitMaterial
      rw [ite_eq_right (by
        intro h
        have v:=congrArg Fin.val h
        change 0=3+(W.slotFactor+11)+2 at v
        omega)]
    unfold texActualMovingRetagCfgMaterial
    change (⟨out localSeed.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:
      Configuration Q (TexActualSuccessShiftA p a) b)=reached
    rw [mode]
  have exactSeam:texActualMovingRetagCfgMaterial
      (fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
        (texActualR6LateReturnRepaintExitMaterial qcore W) i))
      (phaseSpliceOldCfg 3 (phaseSpliceOldCfg (W.slotFactor+11) c))=reached := seam
  have tapeA:c.tapeA=reached.tapeA:=rfl
  have tapeB:c.tapeB=reached.tapeB:=rfl
  have headA:c.headA=reached.headA:=rfl
  simp only [exactSeam,tapeA,tapeB,headA] at actual
  have exactA:(phaseSpliceView (0:Fin 3) reached).tapeA=reached.tapeA:=rfl
  have exactB:(phaseSpliceView (0:Fin 3) reached).tapeB=reached.tapeB:=rfl
  have exactHead:(phaseSpliceView (0:Fin 3) reached).headA=reached.headA:=rfl
  simpa only [seed,paid,y,P,wrap,Work,nav,short,L,localSeed,out,c,K,exactA,exactB,exactHead] using actual

end TwoTapes.Physical.Preparation
