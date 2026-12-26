module
public import WindowTexActualLateNextShortPrefixRowsMaterial
public import WindowTexActualR6LateNextShortAtReachedBranchMaterial
public import WindowTexActualR6LateNextShortTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real nonlast reached branch19 endpoint begins actual range4
next-short. The original short chart comes from the actual writer
and branch custody. Native same S replay and true local firstness
give every paid prefix permanent A, whole B echo and proper return. -/
theorem texActualR6LateNextShortAtReachedBranchPrefixFieldsMaterial {q Q p a b ar k g uUnit vUnit:Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes) (h0:0<a)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b)
    (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (hp:0<p) (E:Fin p≃TexOriginalLogicalRecord k g)
    (F:TexSlotCounterLens b ar) (loB hiB guide:Fin b→Bool)
    (low homeA stop:Fin (TexActualSuccessShiftA p a)→Bool) (homeB:Fin ar→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b)
    (zero returned:Fin Q)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠zero)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠returned)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 4)) x y,
      let cm:=texActualR6CoreModeMaterial q W 4 loc
      let z:=texActualR6RangeExtraIndexMaterial W 4 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (old:Configuration 2 (TexActualSuccessShiftA p a) b)
    (writerReached reached:Configuration Q (TexActualSuccessShiftA p a) b)
    (atMode:reached.state=lift (texActualR6CoreModeMaterial q W 4 ⟨0,by change 0<10; decide⟩))
    (ALo B0 Bc:Int) (u m:Nat) (up:0<u) (mp:0<m) (fit:u≤2*m)
    (atB:reached.headB=ALo) (arithHigh:ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh:B0+Int.ofNat (m-1)=Bc-2)
    (arithChart:∀ i<u,let w:=reached.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortChart:∀ i<m,let w:=old.tapeB (B0+Int.ofNat i); loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (writerShort:∀ z,loB (writerReached.tapeB z)=loB (old.tapeB z) ∧ hiB (writerReached.tapeB z)=hiB (old.tapeB z))
    (branchHeld:∀ z,F.oldWord (reached.tapeB z)=F.oldWord (writerReached.tapeB z))
    (shortFactor:∀ x y,F.oldWord x=F.oldWord y → loB x=loB y ∧ hiB x=hiB y)
    (ownsA ownsB grant:Int→Prop)
    (leaseA:∀ i<m,ownsA (reached.headA+Int.ofNat i) ∧ grant (reached.headA+Int.ofNat i))
    (arithLease:∀ i<u,ownsB (ALo+Int.ofNat i)) (shortLease:∀ i<m,ownsB (B0+Int.ofNat i))
    (launch:Fin uUnit) (workHigh:Fin (TexActualSuccessShiftA p a)→Bool)
    (unit:OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl uUnit vUnit k g)
      (TexTwoTapeOriginalWord (TexActualSuccessShiftA p a) b) (Fin g))
    (fixed:Fin vUnit) (source:CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (coins:CoinTable) (ordinal coin cursor:Nat)
    (latch:Option (LatchedInput (OriginalPaperParallelAction k (Fin g)))) :
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    let seed:=reached
    let paid:=u+(m+(m+m))+u
    let obs:=fun w:Fin (TexActualSuccessShiftA p a)=>consumedPackedKeepB h0 (nav w)
    (∀ t≤paid,(∀ z,obs ((run S seed t).tapeA z)=obs (seed.tapeA z)) ∧ (run S seed t).tapeB=seed.tapeB) ∧
    (∀ t<paid,(run S seed t).state≠returned) ∧
    (∀ t<paid,(run S seed t).state≠zero) := by
  intro nav seed paid obs
  let c:=phaseSpliceView (0:Fin 2) reached
  let L:=texActualR6LateNextShortTableMaterial hw ha hA hp F loB hiB
  let localSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c)
  let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 4 0 (texActualR6LateNextShortRoomMaterial W)
    (texActualR6LateNextShortExitMaterial q W) i)
  have shortNow (i:Nat) (hi:i<m):let w:=c.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    let z:=B0+Int.ofNat i
    obtain ⟨a,b⟩:=shortFactor _ _ (branchHeld z)
    obtain ⟨c0,d0⟩:=writerShort z
    obtain ⟨lo,high⟩:=shortChart i hi
    exact ⟨a.trans (c0.trans lo),b.trans (d0.trans high)⟩
  have actual:=texActualR6LateNextShortAtReachedBranchMaterial W hk C hN hw ha hA hp E F loB hiB guide low homeA stop homeB
    rest lift S zero returned nonzero covered old writerReached reached atMode ALo B0 Bc u m up mp fit atB arithHigh shortHigh
    arithChart shortChart writerShort branchHeld shortFactor ownsA ownsB grant leaseA arithLease shortLease
    launch workHigh unit fixed source coins ordinal coin cursor latch
  have replay : ∀ t≤paid,run S seed t=texActualMovingRetagCfgMaterial out (run L localSeed t):=actual.2.1
  have seam:seed=texActualMovingRetagCfgMaterial out localSeed :=
    (texActualR6LateBranchToShortSeedMaterial W lift reached atMode).symm
  have fields:=texActualLateNextShortMountedPrefixFieldsMaterial h0 hN hw ha hA hp F loB hiB S out localSeed seed paid seam replay
  obtain ⟨early,_,_,_,_,_,_,_,_,_,_⟩:=
    texActualR6LateNextShortMeasuredMaterial hN hw ha hA hp E F loB hiB c rfl
      ALo B0 Bc u m up mp fit atB arithHigh shortHigh arithChart shortNow ownsA ownsB grant leaseA arithLease shortLease
  have avoid (forbidden:Fin Q) (hne:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 4),lift (texActualR6CoreModeMaterial q W 4 loc)≠forbidden) :
      ∀ t<paid,(run S seed t).state≠forbidden := by
    intro t ht bad
    have atState:=congrArg Configuration.state (replay t ht.le)
    rw [atState] at bad
    change out (run L localSeed t).state=forbidden at bad
    have actualEarly:(run L localSeed t).state≠9:=early t ht
    have noExit : texActualR6LateNextShortExitMaterial q W (run L localSeed t).state=none := by
      unfold texActualR6LateNextShortExitMaterial
      rw [ite_eq_right actualEarly]
    unfold out texActualR6MovingRangeSubRetagMaterial at bad
    rw [noExit] at bad
    exact hne _ bad
  exact ⟨fields,avoid returned nonreturn,avoid zero nonzero⟩

end TwoTapes.Physical.Preparation
