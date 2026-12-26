module
public import WindowTexActualFailedSuffixClearRewindMaterial
public import WindowTexOriginalFailedSuffixActuallyFindsStoppedSlotAndIndex
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual returned failure pose has the real authored stop flag.
The selected clear+rewind itself produces zero; the original bounded
scan starts at precisely that attained physical output. No hypothesis
of a future post-clear counter or new guide chart is added. -/
theorem texActualFailedSuffixScanFromClearedMaterial {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b→Bool)
    (low homeA stop : Fin a→Bool) (homeB : Fin raw→Bool)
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
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z) (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z) :
    let clear:=texActualFailedSuffixClearRewindTableMaterial (a:=a) F
    let clearSeed:=phaseSpliceOldCfg 2 c
    let clearPaid:=u+u
    let cleared:=run clear clearSeed clearPaid
    let scanSeed:=phaseSpliceView (0:Fin 21) cleared
    let T:=texOriginalFailedSuffixBoundedFlagCountTable F guide low homeA stop homeB
    let cyclePaid:=1+(4*u+3+K*m)
    let R:=run T scanSeed
    let paid:=stopped*cyclePaid+1
    let y:=R paid
    (∀ t<clearPaid,(run clear clearSeed t).state≠phaseSpliceNewMode 2 (1:Fin 2)) ∧
    cleared.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    (∀ t≤clearPaid,ownsA (run clear clearSeed t).headA ∧ ownsB (run clear clearSeed t).headB) ∧
    (∀ t<paid,(R t).state≠1) ∧ y.state=1 ∧ y.headA=A1+Int.ofNat (stopped*(K*m)) ∧ y.headB=ALo ∧
    y.tapeA=c.tapeA ∧ (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=stopped ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    paid≤(2^u)*((K+12)*m)+1 := by
  intro clear clearSeed clearPaid cleared scanSeed T cyclePaid R paid y
  have ownsA1:ownsA c.headA := by
    rw [atA]
    exact aLease A1 le_rfl (by rw [allocMax]; have nn:(0:Int)≤Int.ofNat ((2^u)*(K*m)-1):=Int.ofNat_le.mpr (Nat.zero_le _); omega)
  obtain ⟨clearEarly,clearHit,clearHeadA,clearHeadB,clearA,clearFields,clearExt,zero,clearVisits⟩:=
    texActualFailedSuffixClearRewindMeasuredMaterial F c entry u up
      (fun i hi=>by rw [atB]; exact ruler i hi) ownsA ownsB counterWrite ownsA1
      (fun i hi=>by rw [atB]; exact arith i hi)
  have sameA:scanSeed.tapeA=c.tapeA := clearA
  have sameOld (z:Int):F.oldWord (scanSeed.tapeB z)=F.oldWord (c.tapeB z) := (clearFields z).1
  have flags (i:Nat) (hi:i≤stopped):stop (scanSeed.tapeA (A1+Int.ofNat (i*(K*m))))=decide (i=stopped) := by
    rw [sameA]; exact actualFlag i hi
  have zeroNow:texSlotCounterValue u (fun i=>F.digit (scanSeed.tapeB (ALo+Int.ofNat i)))=0 := by
    rw [←atB]; exact zero
  have rightNow (z:Int) (lo:ALo≤z) (hi:z≤Bc-1):guide (scanSeed.tapeB z)=decide (z=Bc-1) := by
    rw [guideFactor,sameOld,←guideFactor]
    exact rightChart z lo hi
  have rulerNow (i:Nat) (hi:i<u):let w:=scanSeed.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) := by
    intro w
    have held:=clearFields (ALo+Int.ofNat i)
    exact ⟨held.2.1.trans (ruler i hi).1,held.2.2.trans (ruler i hi).2⟩
  obtain ⟨early,hit,headA,headB,outA,outOld,outExt,marks,value,visits,cost⟩:=
    texOriginalFailedSuffixActuallyFindsStoppedSlotAndIndex F guide low homeA stop homeB guideOld guideFactor scanSeed rfl
      A1 Bp Bc ALo maxA maxB (clearHeadA.trans atA) (clearHeadB.trans atB)
      u K m stopped up mp kp uScale stopLive high span flags zeroNow rightNow rulerNow
      putFirst putLater allocatedSeed allocated guides readFirst readLater allocBase
      (fun z=>by rw [sameA]; exact guideHeld z) allocMax ownsA ownsB counterWrite corridor arith wholeLease bRange
      (fun z lo hi=>by rw [sameA]; exact aChart z lo hi)
      (fun z lo hi=>by rw [sameOld]; exact bChart z lo hi) aLease bLease
  refine ⟨clearEarly,clearHit,clearVisits,early,hit,headA,headB,outA.trans sameA,?_,?_,marks,value,visits,cost⟩
  · intro z; exact (outOld z).trans (sameOld z)
  · intro z away
    exact (outExt z away).trans (clearExt z (fun i hi=>by rw [atB]; exact away i hi))

end TwoTapes.Physical.Preparation
