module
public import WindowTexActualR6FailedSuffixMountedMeasuredQuietMaterial
public import WindowTexActualR6LateCodeThreeOtherDirectRowsMaterial
public import WindowTexActualR6FailedLateContinuationDirectMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The genuine failed-parent clear/scan is measured on the same
complete selected code3/failure/next-short direct overlay. Range7
rows are literally unchanged by the actual range1 writer bank. -/
theorem texActualR6FailedSuffixThroughCodeThreeMeasuredQuietMaterial {q qcore Q p a b raw k g uUnit vUnit : Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hw:0<UnitRulerB (ConsumedPackedB a)) (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA:0<TexActualDetectorDeepRawA a) (hp:0<p) (loB hiB:Fin b→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b) (zero returned:Fin Q)
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin (TexActualSuccessShiftA p a)→Bool) (homeB : Fin raw→Bool)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 7),lift (texActualR6CoreModeMaterial qcore W 7 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (guideOld : Fin raw→Bool) (guideFactor : ∀ w,guide w=guideOld (F.oldWord w))
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (A1 Bp Bc ALo maxA maxB : Int) (atA : c.headA=A1) (atB : c.headB=ALo)
    (u K m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (actualFlag : ∀ i≤stopped,stop (c.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped))
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (putFirst putLater : Fin (TexActualSuccessShiftA p a)→Bool→Bool→Fin (TexActualSuccessShiftA p a))
    (allocatedSeed : Configuration 6 (TexActualSuccessShiftA p a) b) (allocated : Configuration q (TexActualSuccessShiftA p a) b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (readFirst : ∀ y l h,low (putFirst y l h)=l) (readLater : ∀ y l h,low (putLater y l h)=l)
    (allocBase : allocatedSeed.headA=A1) (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (allocMax : maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (ownsA ownsB counterWrite : Int→Prop)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (bRange : Bp≤ALo ∧ ALo≤maxB)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z)
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g) (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let clear:=texActualFailedSuffixClearRewindTableMaterial (a:=TexActualSuccessShiftA p a) F
    let clearLocal:=phaseSpliceOldCfg 2 c
    let clearPaid:=u+u
    let cleared:=run clear clearLocal clearPaid
    let clearOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 7 0 (texActualR6FailedClearRoomMaterial W)
      (texActualR6FailedClearExitMaterial qcore W) i)
    let seed:=texActualMovingRetagCfgMaterial clearOut clearLocal
    let scan:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let scanLocal:=phaseSpliceView (0:Fin 21) cleared
    let scanPaid:=stopped*(1+(4*u+3+K*m))+1
    let scanOut:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 7 4 (texActualR6FailedScanRoomMaterial W)
      (texActualR6FailedScanExitMaterial qcore W) i)
    let finish:=texActualMovingRetagCfgMaterial scanOut (run scan scanLocal scanPaid)
    let paid:=clearPaid+scanPaid
    let P:=texUnitSplitOriginalProgram S zero returned launch workHigh unit
    let wrap (x:Configuration Q (TexActualSuccessShiftA p a) b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
    let Work:=texUnitOriginalRunWork (originalPaperPreDriver P) source coins
    (∀ t≤paid,Work t (wrap seed)=some (wrap (run S seed t),texTwoTapeOriginalQuietReports (run S seed) cursor ordinal 0 t)) ∧
    run S seed paid=finish ∧ finish.state=lift (texActualR6FailedSuffixLateBranchModeMaterial qcore W) ∧
    finish.headA=A1+Int.ofNat (stopped*(K*m)) ∧ finish.headB=ALo ∧ finish.tapeA=c.tapeA ∧
    (∀ z,F.oldWord (finish.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→finish.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=finish.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (finish.tapeB (ALo+Int.ofNat i)))=stopped ∧
    (∀ t≤paid,ownsA (run S seed t).headA ∧ ownsB (run S seed t).headB) ∧
    paid≤2*u+(2^u)*((K+12)*m)+1 := by
  intro clear clearLocal clearPaid cleared clearOut seed scan scanLocal scanPaid scanOut finish paid P wrap Work
  let inner:=texActualR6LateBranchDirectMaterial W F guide low homeA homeB
    (texActualR6LateNextShortDirectMaterial W hw ha hA hp F loB hiB rest)
  have baseCovered (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) (x:Fin (TexActualSuccessShiftA p a)) (v:Fin b) :
      let cm:=texActualR6CoreModeMaterial qcore W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB inner z x v
      S (lift cm) x v=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    intro cm z row
    have actual:=covered loc x v
    have eq:texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v=row :=
      texActualR6LateCodeThreeOtherDirectRowsMaterial W hk C
        (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) 7 (by decide) loc x v
    change S (lift cm) x v=
      ⟨lift (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).state,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).writeA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).writeB,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).moveA,
        (texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x v).moveB⟩ at actual
    rw [eq] at actual
    exact actual
  exact texActualR6FailedSuffixMountedMeasuredQuietMaterial W inner lift S zero returned F guide low homeA stop homeB
    nonzero baseCovered guideOld guideFactor c entry A1 Bp Bc ALo maxA maxB atA atB u K m stopped up mp kp uScale
    stopLive high span actualFlag rightChart ruler putFirst putLater allocatedSeed allocated guides readFirst readLater allocBase guideHeld allocMax
    ownsA ownsB counterWrite corridor arith wholeLease bRange aChart bChart aLease bLease launch workHigh unit fixed source coins ordinal coin cursor latch

end TwoTapes.Physical.Preparation
