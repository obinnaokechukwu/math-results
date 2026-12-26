module
public import WindowTexActualOuterMeasuredPrefixMaterial
public import WindowTexActualOuterClosedEpochChartsMaterial
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Take the actual attained closed configuration and its exact
accumulated Work prefix. Its next root opening input is the
same raw tapes/heads at local state0, not a regenerated record.
The actual clocks and source availability are inherited. The
same explicit enlarged physical arena gives all next opening
and recursive-frame grants, independently of logical k. -/
theorem texActualOuterClosedEpochNextOpenerInputsMaterial
    {q u v a b k g : Nat}
    (P : OriginalPaperPreWorkProgram 2 k (TexUnitSplitControl q u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (totalSource : ∀ i,∃ cmd,source i=some cmd)
    (price K s paid : Nat) (D0 : Int) (growEntry : Fin q)
    (readA : Fin a→Fin k→Fin g×Bool) (low high token first last : Fin b→Bool)
    (closedCfg : Configuration q a b) (virt : Fin v) (ord co cur : Nat)
    (lat : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (initial logical : TexActualVirtualRecordMaterial k g) (reports : List (Fin k→Fin g)) (trees : List ClockTree)
    (closed : TexActualOuterClosedEpochChartsMaterial readA low high token first last growEntry D0 s closedCfg logical) :
    let blocks:=k+10
    let SB:=blocks+15
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let origin : Fin 2→Int:=fun i=>if i=0 then 0 else D0
    let oldN:=2^s
    let N:=2^(s+1)
    let ownsA:=TexActualOuterEpochArenaWithinMaterial (origin 0) arena N
    let ownsB:=TexActualOuterEpochArenaWithinMaterial (origin 1) arena N
    let c:=phaseSpliceView (0:Fin 2) closedCfg
    TexActualOuterMeasuredPrefixMaterial P source coins price arena (s+1) paid origin start
      (texActualNonrootPhysicalWrap (u:=u) closedCfg virt ord co cur lat)
      rows initial logical reports trees →
    0<oldN ∧ 2*oldN=N ∧ c.state=0 ∧ c.headA=0 ∧ c.headB=D0 ∧
    (∀ j,-Int.ofNat (2*oldN-1)≤logical.head j) ∧ (∀ j,logical.head j≤Int.ofNat (2*oldN-1)) ∧
    (∀ z j,readA (c.tapeA z) j=(logical.data j z,decide (z=logical.head j))) ∧
    (∀ i<oldN,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=oldN)) ∧
    (∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1)) ∧
    (s=0 → token (c.tapeB (c.headB-1))=false) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z) ∧
    (∀ i≤4*N,ownsB (c.headB+Int.ofNat i)) ∧
    (∀ i≤s+2,ownsB (c.headB-Int.ofNat i)) ∧
    (∀ z,0≤z → z<Int.ofNat (K*N) → ownsA z) ∧
    (∀ z,c.headB-Int.ofNat (s+1)≤z → z<c.headB-Int.ofNat (s+1)+Int.ofNat (SB*N) → ownsB z) ∧
    cur=epochTotal (s+1) ∧ ord=epochTotal (s+1) ∧ cur≤ord+1 ∧
    ∀ i<N,∃ cmd,source (cur+i)=some cmd :=by
  intro blocks SB arena origin oldN N ownsA ownsB c measured
  have scale : 2*oldN=N:=by dsimp [oldN,N]; rw [Nat.pow_succ,Nat.mul_comm]
  have nextLo : ∀ j,-Int.ofNat (2*oldN-1)≤logical.head j:=by
    intro j
    rw [scale]
    exact closed.nextLo j
  have nextHi : ∀ j,logical.head j≤Int.ofNat (2*oldN-1):=by
    intro j
    rw [scale]
    exact closed.nextHi j
  have headB : c.headB=D0:=closed.bHome
  have master : ∀ i<oldN,let w:=c.tapeB (c.headB+Int.ofNat i);low w=decide (i=0)∧high w=decide (i+1=oldN):=by
    intro i hi
    rw [headB]
    exact closed.master i hi
  have header : ∀ i,0<i → i≤s → let w:=c.tapeB (c.headB-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1):=by
    intro i lo hi
    rw [headB]
    exact closed.header i lo hi
  have empty : s=0 → token (c.tapeB (c.headB-1))=false:=by
    intro z
    rw [headB]
    exact closed.empty z
  have grants:=texActualOuterEpochEnlargedArenaGrantsMaterial k K (s+1) D0
  have bGrant : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i):=by intro i hi; rw [headB]; exact grants.2.1 i hi
  have hGrant : ∀ i≤s+2,ownsB (c.headB-Int.ofNat i):=by intro i hi; rw [headB]; exact grants.2.2.1 i hi
  have frame : ∀ z,c.headB-Int.ofNat (s+1)≤z → z<c.headB-Int.ofNat (s+1)+Int.ofNat (SB*N) → ownsB z:=by
    rw [headB]
    exact grants.2.2.2.2
  have cursor : cur=epochTotal (s+1):=measured.finishCursor
  have ordinal : ord=epochTotal (s+1):=measured.finishOrdinal
  have credit : cur≤ord+1:=by rw [cursor,ordinal]; exact Nat.le_succ _
  exact ⟨Nat.two_pow_pos _,scale,rfl,closed.aHome,headB,nextLo,nextHi,closed.permanent,master,header,empty,grants.1,bGrant,hGrant,
    grants.2.2.2.1,frame,cursor,ordinal,credit,fun i _=>totalSource (cur+i)⟩

end TwoTapes.Physical.Preparation
