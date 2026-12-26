module
public import WindowTexActualR6LateRangeThreeAtReachedReturnMaterial
public import WindowTexActualSelectedCodeThreeBranchSelectorFactorsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Transfer the concrete repaint output to the exact code3 chart.
Inside the reached nonfirst slot the actual painter authors low/high,
short endpoints and false origin; outside it preserves the whole A
word. All B letters are preserved on that same measured trajectory. -/
theorem texActualLateCodeThreeRepaintChartsMaterial {Q qa p a b:Nat}
    (ha0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (S:Table Q (TexActualSuccessShiftA p a) b)
    (before:Configuration Q (TexActualSuccessShiftA p a) b)
    (allocated:Configuration qa (TexActualSuccessShiftA p a) b)
    (paid K m:Nat) (kp:0<K) (A1 maxA Bc:Int)
    (nonfirst:A1<before.headA)
    (atA:(run S before paid).headA=before.headA)
    (atB:(run S before paid).headB=Bc)
    (heldB:(run S before paid).tapeB=before.tapeB)
    (painted:∀ i<K*m,let w:=(run S before paid).tapeA (before.headA+Int.ofNat i);
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))=decide (i+1=K*m) ∧
      texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)=false ∧
      rulerLowBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i=0) ∧
      rulerHighBit (texActualDetectorFixedShortRead hp ha hA w)=decide (i+1=m))
    (outside:∀ z,(∀ i<K*m,z≠before.headA+Int.ofNat i)→(run S before paid).tapeA z=before.tapeA z)
    (allocLow:∀ i<K*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (allocated.tapeA (before.headA+Int.ofNat i))))=decide (i=0))
    (oldLow:∀ z,(∀ i<K*m,z≠before.headA+Int.ofNat i)→
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (before.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (oldHome:∀ z,A1≤z → z≤maxA → (∀ i<K*m,z≠before.headA+Int.ofNat i)→
      texSelectedAllocatorRawOrigin ha0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (before.tapeA z))=decide (z=A1)) :
    let y:=run S before paid
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    y.headA=before.headA ∧ y.headB=Bc ∧ y.tapeB=before.tapeB ∧
    (∀ i<K*m,rulerLowBit (unitRulerBits (nav (y.tapeA (y.headA+Int.ofNat i))))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (nav (y.tapeA (y.headA+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ i<m,rulerLowBit (short (y.tapeA (y.headA+Int.ofNat i)))=decide (i=0)) ∧
    (∀ i<m,rulerHighBit (short (y.tapeA (y.headA+Int.ofNat i)))=decide (i+1=m)) ∧
    (∀ z,rulerLowBit (unitRulerBits (nav (y.tapeA z)))=rulerLowBit (unitRulerBits (nav (allocated.tapeA z)))) ∧
    (∀ z,A1≤z → z≤maxA → texSelectedAllocatorRawOrigin ha0 (nav (y.tapeA z))=decide (z=A1)) := by
  intro y nav short
  have head:y.headA=before.headA:=atA
  have width:m≤K*m := by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt kp)
    simpa only [Nat.one_mul] using this
  refine ⟨atA,atB,heldB,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [head]
    exact (painted i hi).1
  · intro i hi
    rw [head]
    exact (painted i hi).2.1
  · intro i hi
    rw [head]
    exact (painted i (lt_of_lt_of_le hi width)).2.2.2.1
  · intro i hi
    rw [head]
    exact (painted i (lt_of_lt_of_le hi width)).2.2.2.2
  · intro z
    by_cases hit:∃ i<K*m,z=before.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=hit
      exact (painted i hi).1.trans (allocLow i hi).symm
    · have miss:∀ i<K*m,z≠before.headA+Int.ofNat i:=fun i hi eq=>hit ⟨i,hi,eq⟩
      have held:y.tapeA z=before.tapeA z:=outside z miss
      rw [held]
      exact oldLow z miss
  · intro z lo hi
    by_cases hit:∃ i<K*m,z=before.headA+Int.ofNat i
    · obtain ⟨i,h_i,rfl⟩:=hit
      have nonneg:0≤Int.ofNat i:=Int.natCast_nonneg _
      have ne:before.headA+Int.ofNat i≠A1 := by omega
      rw [show decide (before.headA+Int.ofNat i=A1)=false from decide_eq_false ne]
      exact (painted i h_i).2.2.1
    · have miss:∀ i<K*m,z≠before.headA+Int.ofNat i:=fun i hi eq=>hit ⟨i,hi,eq⟩
      have held:y.tapeA z=before.tapeA z:=outside z miss
      rw [held]
      exact oldHome z lo hi miss

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Actual attained range3 return repaint provides code3 charts, not
a hypothesized after-state. The measured native producer gives all
the painted fields, exact raw exterior and full B equality; the
actual nonfirst slot and original allocation chart produce global
home and low observations. -/
theorem texActualR6LateCodeThreeActualRepaintChartsMaterial {qcore Q p a b raw qa k g uUnit vUnit:Nat}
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
    (allocated:Configuration qa (TexActualSuccessShiftA p a) b) (A1 maxA:Int)
    (nonfirst:A1<reached.headA)
    (allocLow:∀ i<W.slotFactor*m,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (allocated.tapeA (reached.headA+Int.ofNat i))))=decide (i=0))
    (oldLow:∀ z,(∀ i<W.slotFactor*m,z≠reached.headA+Int.ofNat i)→
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA z)))=
      rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (allocated.tapeA z))))
    (oldHome:∀ z,A1≤z → z≤maxA → (∀ i<W.slotFactor*m,z≠reached.headA+Int.ofNat i)→
      texSelectedAllocatorRawOrigin h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp (reached.tapeA z))=decide (z=A1))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let K:=W.slotFactor
    let paid:=2+((K*m+(K*m+(if K%2=0 then 1 else m)))+(m+(m+m)))+2
    let y:=run S reached paid
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let short:=texActualDetectorFixedShortRead hp ha hA
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap reached)=some (wrap (run S reached t),texTwoTapeOriginalQuietReports (run S reached) cursor ordinal 0 t)) ∧
    y.state=lift (texActualR6LateReturnResetModeMaterial qcore W) ∧
    (∀ t≤paid,ownsA (run S reached t).headA ∧ ownsB (run S reached t).headB) ∧ paid≤(2*K+8)*m ∧
    y.headA=reached.headA ∧ y.headB=Bc ∧ y.tapeB=reached.tapeB ∧
    (∀ i<K*m,rulerLowBit (unitRulerBits (nav (y.tapeA (y.headA+Int.ofNat i))))=decide (i=0)) ∧
    (∀ i<K*m,rulerHighBit (unitRulerBits (nav (y.tapeA (y.headA+Int.ofNat i))))=decide (i+1=K*m)) ∧
    (∀ i<m,rulerLowBit (short (y.tapeA (y.headA+Int.ofNat i)))=decide (i=0)) ∧
    (∀ i<m,rulerHighBit (short (y.tapeA (y.headA+Int.ofNat i)))=decide (i+1=m)) ∧
    (∀ z,rulerLowBit (unitRulerBits (nav (y.tapeA z)))=rulerLowBit (unitRulerBits (nav (allocated.tapeA z)))) ∧
    (∀ z,A1≤z → z≤maxA → texSelectedAllocatorRawOrigin h0 (nav (y.tapeA z))=decide (z=A1))
 := by
  intro K paid y nav short P wrap Work
  obtain ⟨quiet,_,mode,headA,headB,heldB,painted,_,outside,owned,cap⟩:=
    texActualR6LateRangeThreeAtReachedReturnMaterial W hk C h0 hN hw ha hA hp loB hiB guide F
      low homeA stop homeB rest lift S zero returned nonzero covered reached atMode Bc B0 m kp mp atBc alignment ruler
      ownsA ownsB writesA leaseA leaseB cross launch workHigh unit fixed source coins ordinal coin cursor latch
  have chart:=texActualLateCodeThreeRepaintChartsMaterial h0 hN hw ha hA hp S reached allocated paid K m kp A1 maxA
    Bc nonfirst headA headB heldB painted outside allocLow oldLow oldHome
  exact ⟨quiet,mode,owned,cap,chart⟩

end TwoTapes.Physical.Preparation
