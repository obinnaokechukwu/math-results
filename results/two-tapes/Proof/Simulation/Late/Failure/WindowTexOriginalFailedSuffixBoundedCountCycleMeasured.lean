module
public import WindowTexOriginalLaterDirectBothMeasuredBranchesWithCustody
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reuse the real original measured counter/next-low branch for
the one-time failed suffix index reconstruction. Its stationary
origin is now the actual arithmetic-low, NOT the parent record
left; each B seek is therefore at most the short u-cell corridor.
No repeated O(L) source scans. -/
def texOriginalFailedSuffixBoundedCountCycle {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (low homeA : Fin a→Bool)
    (homeB : Fin raw→Bool) : Table 19 a b :=
  let near := texOriginalRetainedSeekParentRight (a:=a) guide
  let goLow := phaseSpliceTable texOriginalRetainedLeaveRightGuide
    (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
  let seek := phaseSpliceTable near goLow (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2))
  let counter := phaseSpliceTable seek (texSlotCounterAdvanceTable F)
    (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) (0:Fin 6)
  let next := phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low)
    (phaseSpliceNewMode 6 (4:Fin 6)) (0:Fin 3)
  let homes := phaseSpliceTable (texOriginalWritebackParkedALeftTable homeA)
    (texOriginalWritebackParkedBLeftTable (fun w=>homeB (F.oldWord w))) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable next homes (phaseSpliceOldMode 3 (phaseSpliceNewMode 6 (5:Fin 6))) (phaseSpliceOldMode 2 (0:Fin 2))

def texOriginalFailedSuffixBoundedCountDone : Fin 19 := phaseSpliceOldMode 4 (phaseSpliceNewMode 12 (2:Fin 3))

theorem texOriginalFailedSuffixBoundedCountCycleMeasured {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool) (c : Configuration 2 a b)
    (entry : c.state=0) (Bc ALo : Int) (atB : c.headB=ALo) (span : ALo≤Bc-1)
    (u j K m : Nat) (up : 0<u) (width : 0<K*m) (small : j+1<2^u)
    (high : ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,ALo≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (putFirst putLater : Fin a→Bool→Bool→Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (low : Fin a→Bool)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (atA : c.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int→Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,ALo≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i) ∧ counterWrite (ALo+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA) (bRange : Bp≤ALo ∧ ALo≤maxB)
    (homeA : Fin a→Bool) (homeB : Fin raw→Bool)
    (aChart : ∀ z,A1≤z→z≤maxA→homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z→z≤maxB→homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let T := texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let seed := phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)))
    let paid := 4*u+3+K*m
    let R := run T seed
    let y := R paid
    (∀ t<paid,(R t).state≠texOriginalFailedSuffixBoundedCountDone) ∧
    y.state=texOriginalFailedSuffixBoundedCountDone ∧ y.headA=allocatedSeed.headA+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=ALo ∧
    y.tapeA=c.tapeA ∧ (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j+1 ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T seed paid R y
  have branch := texOriginalLaterDirectBothMeasuredBranchesWithCustody F guide c entry ALo Bc ALo atB span
    u j K m up width high rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides
    low readFirst readLater atA guideHeld ownsA ownsB counterWrite ownA corridor arith wholeLease
    A1 Bp maxA maxB aRange bRange homeA homeB aChart bChart aLease bLease
  obtain ⟨_,heldA,heldRaw,heldOutside,marked,more,_⟩ := branch
  obtain ⟨atStop,index,visits,first⟩ := more small
  have clock : ((Bc-1)-ALo).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)+2*u+(1+K*m)=paid := by
    dsimp [paid]
    have pred : Int.ofNat (u-1)+1=Int.ofNat u := by
      have eq : u-1+1=u := by omega
      have cast:=congrArg Int.ofNat eq
      exact (Int.ofNat_add_ofNat (u-1) 1).trans cast
    have addr1 : (Bc-1)-ALo=Int.ofNat u := by omega
    have addr2 : (Bc-1)-1-ALo=Int.ofNat (u-1) := by omega
    have h₁ : ((Bc-1)-ALo).toNat=u := congrArg Int.toNat addr1
    have h₂ : ((Bc-1)-1-ALo).toNat=u-1 := congrArg Int.toNat addr2
    rw [h₁,h₂]
    omega
  rw [clock] at atStop visits first
  change y=⟨texOriginalFailedSuffixBoundedCountDone,_,_,_,ALo⟩ at atStop
  refine ⟨fun t ht=>(first t ht).1,?_,?_,?_,?_,?_,?_,?_,?_,visits⟩
  · rw [atStop]
  · rw [atStop]
  · rw [atStop]
  · rw [atStop]
    exact heldA
  · rw [atStop]
    exact heldRaw
  · rw [atStop]
    exact heldOutside
  · rw [atStop]
    exact marked
  · rw [atStop]
    exact index

/-- Each physical count/reanchor cycle including its flag test costs
only O(m), using the literal scale u≤2m; not O(L) per slot. -/
theorem texOriginalFailedSuffixBoundedCountCycleCost (K m u : Nat) (mp : 0<m) (up : u≤2*m) :
    1+(4*u+3+K*m)≤(K+12)*m := by
  rw [Nat.add_mul]
  omega

end TwoTapes.Physical.Preparation
