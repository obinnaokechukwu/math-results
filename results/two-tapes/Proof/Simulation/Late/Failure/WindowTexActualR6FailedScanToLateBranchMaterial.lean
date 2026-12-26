module
public import WindowTexActualR6FailedSuffixMountedMeasuredQuietMaterial
public import WindowTexActualR6LateBranchMeasuredQuietMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual attained failed scan terminal is exactly the seed of
the literal late branch19 on the same outer S, not a fresh guessed
configuration. It changes no tape or head and adds no paid tick. -/
theorem texActualR6FailedScanToLateBranchSeedMaterial {q Q a b:Nat} (W:TexActualR6CoreWidthsMaterial)
    (lift:Fin (q+texActualR6CoreExtraMaterial W)→Fin Q) (finish:Configuration Q a b)
    (mode:finish.state=lift (texActualR6FailedSuffixLateBranchModeMaterial q W)) :
    let c:=phaseSpliceView (0:Fin 2) finish
    let localSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)))
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial q W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
      (texActualR6LateBranchExitMaterial q W) i)
    texActualMovingRetagCfgMaterial out localSeed=finish := by
  intro c localSeed out
  have localMode : localSeed.state=(0:Fin 19) := rfl
  have outZero : out localSeed.state=finish.state := by
    rw [localMode,mode]
    unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateBranchExitMaterial
    rw [ite_eq_right (by decide : (0:Fin 19)≠texActualR6LateBranchMoreModeMaterial),
      ite_eq_right (by decide : (0:Fin 19)≠texActualR6LateBranchLastModeMaterial)]
    exact congrArg lift (texActualR6LateBranchEntryMatchesFailedScanMaterial q W)
  change (⟨out localSeed.state,finish.tapeA,finish.tapeB,finish.headA,finish.headB⟩ : Configuration Q a b)=finish
  rw [outZero]

/-- Derive every late branch input chart from the reached failed scan
receipt: raw A unchanged, exact physical B old word and arithmetic
index/rulers, and actual stopped-slot lease. All premises are literal
fields of the measured failed scan plus its original allocation. -/
theorem texActualFailedScanLateBranchInputChartsMaterial {q Q a b raw:Nat}
    (F:TexSlotCounterLens b raw) (guide:Fin b→Bool) (guideOld:Fin raw→Bool)
    (guideFactor:∀ w,guide w=guideOld (F.oldWord w))
    (low homeA:Fin a→Bool) (homeB:Fin raw→Bool)
    (c:Configuration 2 a b) (finish:Configuration Q a b)
    (allocatedSeed:Configuration 6 a b) (allocated:Configuration q a b)
    (A1 Bp Bc ALo maxA maxB:Int) (u stopped K m:Nat)
    (kp:0<K) (mp:0<m) (live:stopped<2^u)
    (allocBase:allocatedSeed.headA=A1)
    (maxEq:maxA=A1+Int.ofNat ((2^u)*(K*m)-1))
    (aNow:finish.headA=A1+Int.ofNat (stopped*(K*m)))
    (bNow:finish.headB=ALo) (heldA:finish.tapeA=c.tapeA)
    (heldOld:∀ z,F.oldWord (finish.tapeB z)=F.oldWord (c.tapeB z))
    (marks:∀ i<u,let w:=finish.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (value:texSlotCounterValue u (fun i=>F.digit (finish.tapeB (ALo+Int.ofNat i)))=stopped)
    (guideHeld:∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (rightChart:∀ z,ALo≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (aChart:∀ z,A1≤z → z≤maxA → homeA (c.tapeA z)=decide (z=A1))
    (bChart:∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (c.tapeB z))=decide (z=Bp)) :
    let x:=phaseSpliceView (0:Fin 2) finish
    x.state=0 ∧ x.headA=allocatedSeed.headA+Int.ofNat (stopped*(K*m)) ∧ x.headB=ALo ∧
    (∀ z,ALo≤z → z≤Bc-1 → guide (x.tapeB z)=decide (z=Bc-1)) ∧
    (∀ z,low (x.tapeA z)=low (allocated.tapeA z)) ∧
    (∀ i<u,let w:=x.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (x.tapeB (ALo+Int.ofNat i)))=stopped ∧
    (A1≤x.headA ∧ x.headA≤maxA) ∧
    (∀ z,A1≤z → z≤maxA → homeA (x.tapeA z)=decide (z=A1)) ∧
    (∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (x.tapeB z))=decide (z=Bp)) := by
  intro x
  refine ⟨rfl,?_,bNow,?_,?_,marks,value,?_,?_,?_⟩
  · change finish.headA=_
    rw [aNow,allocBase]
  · intro z lo hi
    change guide (finish.tapeB z)=_
    rw [guideFactor,heldOld,←guideFactor]
    exact rightChart z lo hi
  · intro z
    change low (finish.tapeA z)=_
    rw [heldA]
    exact guideHeld z
  · change A1≤finish.headA ∧ finish.headA≤maxA
    rw [aNow,maxEq]
    have pos:0<K*m := Nat.mul_pos kp mp
    have step:(stopped+1)*(K*m)≤(2^u)*(K*m) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt live)
    have cap:stopped*(K*m)≤(2^u)*(K*m)-1 := by rw [Nat.add_mul,Nat.one_mul] at step; omega
    have cast:Int.ofNat (stopped*(K*m))≤Int.ofNat ((2^u)*(K*m)-1) := Int.ofNat_le.mpr cap
    have nonneg:0≤Int.ofNat (stopped*(K*m)) := Int.natCast_nonneg _
    omega
  · intro z lo hi
    change homeA (finish.tapeA z)=_
    rw [heldA]
    exact aChart z lo hi
  · intro z lo hi
    change homeB (F.oldWord (finish.tapeB z))=_
    rw [heldOld]
    exact bChart z lo hi

end TwoTapes.Physical.Preparation
