module
public import WindowTexOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow
public import WindowTexCounterActualArbitrarySlotDecision
public import WindowTexOriginalResumeNextSlotLowFromActualPaintedFrame
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Successful moving shift has really retired its saved marker
and authored emitted=false at the active slot low. From that
actual S pose perform the original measured arithmetic seek,
actual increment and next allocated slot walk. The arithmetic
index is the real zero-based current ordinal; the last path is
not taken here because a genuine successful shift is nonlast. -/
theorem texOriginalActualMovingAdvanceAfterShift {q a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (A1 W Bc arithmeticLow : Int) (m n u j K : Nat) (mp : 0<m) (np : 10≤n) (up : 0<u) (uCap : u≤2*m)
    (Kp : 8≤K) (more : j+1<2^u)
    (atA : c.headA=A1+Int.ofNat (j*(K*m))) (atB : c.headB=W+Int.ofNat (7*m+1))
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (putFirst putLater : Fin a → Bool → Bool → Fin a)
    (allocatedSeed : Configuration 6 a b) (allocated : Configuration q a b)
    (origin : allocatedSeed.headA=A1)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (low : Fin a → Bool) (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (corridor : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i)∧writesB (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t))) :
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
    let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
    let counter:=phaseSpliceTable route (texSlotCounterAdvanceTable F) (5:Fin 6) (0:Fin 6)
    let T:=phaseSpliceTable counter (texOriginalResumeNextSlotLowTable low) (10:Fin 12) (0:Fin 3)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)
    let paid:=d+2*u+(1+K*m)
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c))
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=14 ∧
    y.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=arithmeticLow ∧ y.tapeA=c.tapeA ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (arithmeticLow+Int.ofNat i)))=j+1 ∧
    (∀ z,F.oldWord (y.tapeB z)=F.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠arithmeticLow+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    paid≤(n+K+6)*m := by
  intro near goLow route counter T d paid seed R y
  have span : c.headB≤Bc-1 := by
    have h : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have bound : 7*m+1+1≤(n+2)*m := by omega
    have rawBound : Int.ofNat (7*m+1+1)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr bound
    have cast : Int.ofNat (7*m+1+1)=Int.ofNat (7*m+1)+1 := (Int.ofNat_add_ofNat (7*m+1) 1).symm
    rw [cast] at rawBound
    rw [atB,layout]
    omega
  let routeSeed:=phaseSpliceOldCfg 4 c
  have found:=texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow F guide c entry c.headA c.headB Bc arithmeticLow rfl rfl span u up high rightChart ruler
    ownsA ownsB park corridor (fun i hi=>(arith i hi).1)
  let routeStop:=run route routeSeed d
  have aMode:routeStop.state=5:=congrArg Configuration.state found.2.1
  let x:=phaseSpliceView (0:Fin 6) routeStop
  have stopExact : routeStop=⟨5,c.tapeA,c.tapeB,c.headA,arithmeticLow⟩ := found.2.1
  have xExact:x=⟨0,c.tapeA,c.tapeB,c.headA,arithmeticLow⟩:=by
    change phaseSpliceView (0:Fin 6) routeStop=_
    rw [stopExact] ; rfl
  have xB : x.headB=arithmeticLow := by rw [xExact]
  obtain ⟨_,_,cEarly,cMode,cB,cVisit,_,cRaw,cOff,cMarks,_⟩:=
    texSlotCounterAdvanceMeasured F x u up rfl ownsA ownsB writesB (by rw [xExact]; exact park)
      (by rw [xExact]; exact arith) (by rw [xExact]; exact ruler)
  obtain ⟨_,_,_,cMore,_⟩:=
    texSlotCounterActualSlotDecision F x u j up rfl (by rw [xExact]; exact index)
      ownsA ownsB writesB (by rw [xExact]; exact park) (by rw [xExact]; exact arith) (by rw [xExact]; exact ruler)
  let v:=run (texSlotCounterAdvanceTable F) x (2*u)
  have vMode:v.state=4:=(cMore more).1
  have vIndex:texSlotCounterValue u (fun i=>F.digit (v.tapeB (arithmeticLow+Int.ofNat i)))=j+1:=by
    have h:=(cMore more).2
    change texSlotCounterValue u (fun i=>F.digit (v.tapeB (x.headB+Int.ofNat i)))=j+1 at h
    rw [xB] at h
    exact h
  have measuredR:TexOriginalMeasuredWriteBank route routeSeed d routeStop ownsA ownsB:=
    ⟨by rw [aMode]; exact found.1,rfl,found.2.2⟩
  have measuredC:TexOriginalMeasuredWriteBank (texSlotCounterAdvanceTable F) x (2*u) v ownsA ownsB:=
    ⟨by rw [vMode]; intro t ht; exact (cEarly t ht).1,rfl,fun t ht=>(cVisit t ht).2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend route (texSlotCounterAdvanceTable F) routeSeed routeStop (0:Fin 6) v d (2*u)
    (Nat.mul_pos (by decide) up) ownsA ownsB measuredR measuredC
  rw [aMode] at joined
  let z:=phaseSpliceView (0:Fin 3) (phaseSpliceNewCfg 6 v)
  have zA:z.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)):=by
    change v.headA=_
    rw [(cVisit _ le_rfl).1,xExact,origin,atA]
  have zB:z.headB=arithmeticLow:=by change v.headB=_; rw [cB,xExact]
  have zTape:z.tapeA=c.tapeA:=by change v.tapeA=_; rw [(cVisit _ le_rfl).2.1,xExact]
  have advance:=texOriginalResumeNextSlotLowFromActualPaintedFrame K m (2^u) j (Nat.mul_pos (by omega) mp) more
    putFirst putLater allocatedSeed allocated guides low readFirst readLater z rfl zA
    (by rw [zTape]; exact guideHeld) ownsA ownsB (by rw [origin]; exact wholeLease) (cVisit _ le_rfl).2.2.2
  rw [origin,zB] at advance
  let out : Configuration 3 a b:=⟨2,z.tapeA,z.tapeB,A1+Int.ofNat ((j+1)*(K*m)),arithmeticLow⟩
  have measuredN:TexOriginalMeasuredWriteBank (texOriginalResumeNextSlotLowTable low) z (1+K*m) out ownsA ownsB:=
    ⟨advance.1,advance.2.1,advance.2.2⟩
  have full:=texOriginalMeasuredWriteBankAppend counter (texOriginalResumeNextSlotLowTable low) (phaseSpliceOldCfg 6 routeSeed)
    (phaseSpliceNewCfg 6 v) (0:Fin 3) out (d+2*u) (1+K*m) (by omega) ownsA ownsB joined measuredN
  rw [show (phaseSpliceNewCfg 6 v).state=10 from congrArg (phaseSpliceNewMode 6) vMode] at full
  have endExact:y=phaseSpliceNewCfg 12 out:=full.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endExact]
    exact full
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · rw [endExact]
    rfl
  · rw [endExact]; exact zTape
  · rw [endExact]; exact vIndex
  · intro v; rw [endExact]; exact (cRaw _ le_rfl v).trans (by rw [xExact])
  · intro v away; rw [endExact]; exact (cOff _ le_rfl v (by rw [xExact]; exact away)).trans (by rw [xExact])
  · intro i hi; rw [endExact]
    have h:=cMarks i hi
    change F.digit (v.tapeB (x.headB+Int.ofNat i))=_ ∧ F.lo (v.tapeB (x.headB+Int.ofNat i))=_ ∧ F.hi (v.tapeB (x.headB+Int.ofNat i))=_ at h
    rw [xB] at h
    exact h.2
  · let rightTicks := ((Bc-1)-c.headB).toNat+1
    have cast1 : Int.ofNat ((Bc-1)-c.headB).toNat=(Bc-1)-c.headB := Int.toNat_of_nonneg (by omega)
    have rightCast : Int.ofNat rightTicks=Int.ofNat ((Bc-1)-c.headB).toNat+1 :=
      (Int.ofNat_add_ofNat _ 1).symm
    have mulEq : (n+2)*m=n*m+2*m := by rw [Nat.add_mul]
    have mulCast : Int.ofNat ((n+2)*m)=Int.ofNat (n*m)+Int.ofNat (2*m) := by
      rw [mulEq]
      exact (Int.ofNat_add_ofNat _ _).symm
    have reserve : Int.ofNat (4*m)≤Int.ofNat (7*m+1) := Int.ofNat_le.mpr (by omega)
    have twice : Int.ofNat (4*m)=Int.ofNat (2*m)+Int.ofNat (2*m) := by
      have split : 4*m=2*m+2*m := by omega
      rw [split]
      exact (Int.ofNat_add_ofNat _ _).symm
    rw [twice] at reserve
    have rightBound : rightTicks+2*m≤n*m := by
      apply Int.ofNat_le.mp
      change Int.ofNat (rightTicks+2*m)≤Int.ofNat (n*m)
      have billCast : Int.ofNat (rightTicks+2*m)=Int.ofNat rightTicks+Int.ofNat (2*m) :=
        (Int.ofNat_add_ofNat _ _).symm
      rw [billCast,rightCast,cast1,atB,layout,mulCast]
      omega
    have lowEq : (Bc-1)-1-arithmeticLow=Int.ofNat (u-1) := by omega
    have lowTicks : ((Bc-1)-1-arithmeticLow).toNat+1=u := by
      rw [lowEq]
      change u-1+1=u
      omega
    have bill : paid=rightTicks+1+u+2*u+(1+K*m) := by
      dsimp only [paid,d,rightTicks]
      rw [show 1+((Bc-1)-1-arithmeticLow).toNat+1=1+u by omega]
      omega
    have cap : (n+K+6)*m=n*m+K*m+6*m := by rw [Nat.add_mul,Nat.add_mul]
    rw [bill,cap]
    omega

end TwoTapes.Physical.Preparation
