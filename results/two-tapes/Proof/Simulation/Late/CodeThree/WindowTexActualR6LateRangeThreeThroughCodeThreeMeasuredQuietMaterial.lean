module
public import WindowTexActualR6LateRangeThreeMountedPaidMaterial
public import WindowTexOriginalParentActuallyReauthorsReturnedSlot
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6FailedLateContinuationOtherRowsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Same actual outer S late child return: true Aj/Bc physical
nonfirst repaint through the parent short ruler. The attained
whole-slot and short markers, all raw B, exterior and paid clock
are transported to range1 reset0 without an extra tick. -/
theorem texActualR6LateRangeThreeMeasuredQuietMaterial {qcore Q p a b k g uUnit vUnit:Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b)
    (zero returned:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 3),lift (texActualR6CoreModeMaterial qcore W 3 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (c:Configuration 3 (TexActualSuccessShiftA p a) b) (entry:c.state=0)
    (Bc B0:Int) (m:Nat) (kp:0<W.slotFactor) (mp:0<m)
    (atBc:c.headB=Bc) (alignment:B0+Int.ofNat (m-1)=Bc-2)
    (ruler:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB writesA:Int→Prop)
    (leaseA:∀ i<W.slotFactor*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB:∀ i<m,ownsB (B0+Int.ofNat i)) (cross:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let K:=W.slotFactor
    let L:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
    let paid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
      (texActualR6LateReturnRepaintExitMaterial qcore W) i)
    let seed:=texActualMovingRetagCfgMaterial out localSeed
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
  intro K L localSeed paid out seed y nav short P wrap Work
  obtain ⟨early,hit,headA,headB,heldB,visits,flags,keep,outside,bill⟩:=
    texOriginalParentActuallyReauthorsReturnedSlot (K:=K) h0 hN hw ha hA hp false loB hiB c entry Bc B0 m
      kp mp atBc alignment ruler ownsA ownsB writesA leaseA leaseB cross
  obtain ⟨replay,quiet,endMode,allVisits⟩:=texActualR6LateRangeThreeMountedPaidMaterial W h0 hN hw ha hA hp loB hiB rest
    lift S zero nonzero covered localSeed paid early hit ownsA ownsB visits
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch workHigh unit fixed seed source coins ordinal coin cursor paid latch quiet
  have endpoint:y=texActualMovingRetagCfgMaterial out (run L localSeed paid) := replay paid le_rfl
  refine ⟨work,replay,endMode,?_,?_,?_,?_,?_,?_,allVisits,bill⟩
  · rw [endpoint]
    exact headA
  · rw [endpoint]
    exact headB
  · rw [endpoint]
    exact heldB
  · intro i hi
    rw [endpoint]
    have h:=flags i hi
    exact ⟨h.1,h.2.1,h.2.2.1.trans (by rfl),h.2.2.2.1,h.2.2.2.2⟩
  · intro z
    rw [endpoint]
    exact keep z
  · intro z away
    rw [endpoint]
    exact outside z away

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Same actual outer S late child return: true Aj/Bc physical
nonfirst repaint through the parent short ruler. The attained
whole-slot and short markers, all raw B, exterior and paid clock
are transported to range1 reset0 without an extra tick. -/
theorem texActualR6LateRangeThreeThroughCodeThreeMeasuredQuietMaterial {qcore Q p a b raw k g uUnit vUnit:Nat}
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
    (c:Configuration 3 (TexActualSuccessShiftA p a) b) (entry:c.state=0)
    (Bc B0:Int) (m:Nat) (kp:0<W.slotFactor) (mp:0<m)
    (atBc:c.headB=Bc) (alignment:B0+Int.ofNat (m-1)=Bc-2)
    (ruler:∀ i<m,let w:=c.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB writesA:Int→Prop)
    (leaseA:∀ i<W.slotFactor*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB:∀ i<m,ownsB (B0+Int.ofNat i)) (cross:∀ i≤2,ownsB (Bc-Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let K:=W.slotFactor
    let L:=texOriginalActualMovingRepaintTable (K:=K) h0 hN hw ha hA hp loB hiB
    let localSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (K+11) c)
    let paid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 3 0 (texActualR6LateReturnRepaintRoomMaterial W)
      (texActualR6LateReturnRepaintExitMaterial qcore W) i)
    let seed:=texActualMovingRetagCfgMaterial out localSeed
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
  intro K L localSeed paid out seed y nav short P wrap Work
  have baseCovered (loc:Fin (texActualR6CoreRangeWidthMaterial W 3)) (x:Fin (TexActualSuccessShiftA p a)) (v:Fin b) :
      let cm:=texActualR6CoreModeMaterial qcore W 3 loc
      let z:=texActualR6RangeExtraIndexMaterial W 3 loc
      let row:=texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest z x v
      S (lift cm) x v=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    have actual:=covered loc x v
    have eq:texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v=row :=
      texActualR6FailedLateContinuationOtherRowsMaterial W hk C hw ha hA hp F loB hiB guide low homeA stop homeB
        (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest) 3 (by decide) (by decide) (by decide) loc x v
    change S (lift cm) x v=
      ⟨lift (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v).state,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v).writeA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v).writeB,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v).moveA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB (texActualR6LateRangeThreeDirectMaterial W h0 hN hw ha hA hp loB hiB rest)) z x v).moveB⟩ at actual
    rw [eq] at actual
    exact actual
  exact texActualR6LateRangeThreeMeasuredQuietMaterial W h0 hN hw ha hA hp loB hiB rest lift S zero returned
    nonzero baseCovered c entry Bc B0 m kp mp atBc alignment ruler ownsA ownsB writesA leaseA leaseB cross
    launch workHigh unit fixed source coins ordinal coin cursor latch

end TwoTapes.Physical.Preparation
