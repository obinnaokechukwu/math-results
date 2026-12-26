module
public import WindowTexActualR6FailedSuffixMountedChainMaterial
public import WindowTexActualFailedSuffixScanFromClearedMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Real failed parent at A1/arithmetic low, actual stopped flag and
selected allocated slots. Clear and scan run on a single measured
physical S whose exact range7 rows are covered above. No code tick
between subbanks or arbitrary post-clear configuration. The whole
paid quiet Work prefix is verified with the real final index and
actual next/last producing mode. -/
theorem texActualR6FailedSuffixMountedMeasuredQuietMaterial {q qcore Q a b raw k g uUnit vUnit : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) a b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q a b) (zero returned:Fin Q)
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 7),lift (texActualR6CoreModeMaterial qcore W 7 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 7)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 7 loc
      let z:=texActualR6RangeExtraIndexMaterial W 7 loc
      let row:=texActualR6FailedSuffixDirectMaterial W F guide low homeA stop homeB rest z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (guideOld : Fin raw→Bool) (guideFactor : ∀ w,guide w=guideOld (F.oldWord w))
    (c : Configuration 2 a b) (entry : c.state=0)
    (A1 Bp Bc ALo maxA maxB : Int) (atA : c.headA=A1) (atB : c.headB=ALo)
    (u K m stopped : Nat) (up : 0<u) (mp : 0<m) (kp : 0<K) (uScale : u≤2*m)
    (stopLive : stopped<2^u) (high : ALo+Int.ofNat (u-1)=Bc-2) (span : ALo≤Bc-1)
    (actualFlag : ∀ i≤stopped,stop (c.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped))
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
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
    (launch:Fin uUnit) (workHigh:Fin a→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g) (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat) (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let clear:=texActualFailedSuffixClearRewindTableMaterial (a:=a) F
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
    let wrap (x:Configuration Q a b):=texActualNonrootPhysicalWrap (u:=uUnit) x fixed ordinal coin cursor latch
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
  obtain ⟨earlyClear,hitClear,visitsClear,earlyScan,hitScan,atA',atB',heldA,heldOld,heldExt,marks,value,visitsScan,cost⟩:=
    texActualFailedSuffixScanFromClearedMaterial F guide low homeA stop homeB guideOld guideFactor c entry
      A1 Bp Bc ALo maxA maxB atA atB u K m stopped up mp kp uScale stopLive high span actualFlag rightChart ruler
      putFirst putLater allocatedSeed allocated guides readFirst readLater allocBase guideHeld allocMax
      ownsA ownsB counterWrite corridor arith wholeLease bRange aChart bChart aLease bLease
  obtain ⟨endpoint,quiet,visits,mode⟩:=texActualR6FailedSuffixMountedChainMaterial W F guide low homeA stop homeB rest lift S zero nonzero covered
    c clearPaid scanPaid earlyClear hitClear ownsA ownsB visitsClear earlyScan hitScan visitsScan
  have work:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch workHigh unit fixed seed source coins ordinal coin cursor paid latch quiet
  refine ⟨work,endpoint,mode,atA',atB',heldA,heldOld,heldExt,marks,value,visits,?_⟩
  have bound:scanPaid≤(2^u)*((K+12)*m)+1 := cost
  change u+u+scanPaid≤2*u+(2^u)*((K+12)*m)+1
  omega

end TwoTapes.Physical.Preparation
