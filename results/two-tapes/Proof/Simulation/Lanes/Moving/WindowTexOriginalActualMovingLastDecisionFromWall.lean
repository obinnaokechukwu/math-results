module
public import WindowTexOriginalActualLastCounterRead
public import WindowTexOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual post-moving return at Aj/W-high reaches original
arithmetic low along the genuine caller-right guide, then
reads the unchanged ordinal. Last result is actual all-one
counter, not a supplied Boolean or incremented index. Both
physical terminal modes are unhit before the selected cut. -/
theorem texOriginalActualMovingLastDecisionFromWall {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (Aj W Bc arithmeticLow : Int)
    (m n u j : Nat) (mp : 0<m) (np : 10≤n) (up : 0<u) (uCap : u≤2*m)
    (atA : c.headA=Aj) (atB : c.headB=W+Int.ofNat (6*m))
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (arithmeticLow+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (ownsA ownsB : Int → Prop) (park : ownsA Aj)
    (corridor : ∀ z,c.headB≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i)) :
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
    let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
    let read:=texOriginalActualLastCounterReadRows (a:=a) F
    let T:=phaseSpliceTable route read (5:Fin 6) (0:Fin 4)
    let seed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 4 c)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)
    let paid:=d+u
    let R:=run T seed
    let y:=R paid
    (∀ t<paid,(R t).state≠(8:Fin 10)∧(R t).state≠(9:Fin 10)) ∧
    y.state=(if j+1=2^u then (9:Fin 10) else 8) ∧ y.headA=Aj ∧ y.headB=Bc-2 ∧
    y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ j<2^u ∧ paid≤(n+4)*m := by
  intro near goLow route read T seed d paid R y
  have wallBound:c.headB≤Bc-1:=by
    have cap : 12*m≤(n+2)*m := Nat.mul_le_mul_right m (by omega)
    have bound : 6*m+1≤(n+2)*m := by omega
    have rawBound : Int.ofNat (6*m+1)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr bound
    have cast : Int.ofNat (6*m+1)=Int.ofNat (6*m)+1 := (Int.ofNat_add_ofNat (6*m) 1).symm
    rw [cast] at rawBound
    rw [atB,layout]
    omega
  have sought:=texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow F guide c entry Aj c.headB Bc arithmeticLow
    atA rfl wallBound u up high rightChart ruler ownsA ownsB park corridor arith
  let stop:=run route (phaseSpliceOldCfg 4 c) d
  let x:=phaseSpliceView (0:Fin 4) stop
  have stopExact : stop=⟨5,c.tapeA,c.tapeB,Aj,arithmeticLow⟩ := sought.2.1
  have xExact:x=⟨0,c.tapeA,c.tapeB,Aj,arithmeticLow⟩:=by
    change phaseSpliceView (0:Fin 4) stop=_
    rw [stopExact] ; rfl
  obtain ⟨early,mode,aHead,bHead,held,bound⟩:=
    texOriginalActualLastCounterRead F x rfl u j up (by rw [xExact]; exact index)
      (fun i hi=>by rw [xExact]; exact (ruler i hi).2) ownsA ownsB (by rw [xExact]; exact park)
      (fun i hi=>by rw [xExact]; exact arith i hi)
  let out:=run read x u
  have stopMode:stop.state=5:=congrArg Configuration.state stopExact
  have measuredRoute:TexOriginalMeasuredWriteBank route (phaseSpliceOldCfg 4 c) d stop ownsA ownsB:=
    ⟨by rw [stopMode]; exact sought.1,rfl,sought.2.2⟩
  have measuredRead:TexOriginalMeasuredWriteBank read x u out ownsA ownsB:=by
    refine ⟨?_,rfl,?_⟩
    · rw [mode]
      intro t ht
      by_cases last:j+1=2^u
      · rw [ite_eq_left last]; exact (early t ht).2
      · rw [ite_eq_right last]; exact (early t ht).1
    · intro t ht; exact (held t ht).2.2
  have joined:=texOriginalMeasuredWriteBankAppend route read (phaseSpliceOldCfg 4 c) stop (0:Fin 4) out d u up ownsA ownsB measuredRoute measuredRead
  rw [stopMode] at joined
  obtain ⟨pre,post⟩:=runPhaseSpliceAtFirst route read (5:Fin 6) (0:Fin 4) (phaseSpliceOldCfg 4 c) d stopMode sought.1
  have preExact (i : Nat) (hi:i≤d) : R i=phaseSpliceOldCfg 4 (run route (phaseSpliceOldCfg 4 c) i) := pre i hi
  have postExact (i : Nat) : R (d+(i+1))=phaseSpliceNewCfg 6 (run read x (i+1)) := post i
  have actual:y=phaseSpliceNewCfg 6 out:=joined.atStop
  refine ⟨?_,?_,?_,?_,?_,?_,joined.visits,bound,?_⟩
  · intro t ht
    by_cases before:t≤d
    · rw [preExact t before]
      constructor <;> intro eq <;> have v:=congrArg Fin.val eq <;> have b:=(run route (phaseSpliceOldCfg 4 c) t).state.isLt <;>
        dsimp [phaseSpliceOldCfg,phaseSpliceOldMode] at v <;> omega
    · have time:t=d+(t-d-1+1):=by omega
      have earlyTime:t-d-1+1<u := by dsimp [paid] at ht; omega
      rw [time,postExact (t-d-1)]
      constructor
      · intro eq; apply (early _ earlyTime).1; apply Fin.ext
        have v:=congrArg Fin.val eq
        change 6+(run read x (t-d-1+1)).state.val=6+2 at v
        exact Nat.add_left_cancel v
      · intro eq; apply (early _ earlyTime).2; apply Fin.ext
        have v:=congrArg Fin.val eq
        change 6+(run read x (t-d-1+1)).state.val=6+3 at v
        exact Nat.add_left_cancel v
  · rw [actual]
    change phaseSpliceNewMode 6 out.state=_
    rw [show out.state=(if j+1=2^u then (3:Fin 4) else 2) from mode]
    split <;> rfl
  · rw [actual]
    change out.headA=Aj
    exact aHead.trans (by rw [xExact])
  · rw [actual]
    change out.headB=Bc-2
    exact bHead.trans (by rw [xExact]; exact high)
  · rw [actual]
    change out.tapeA=c.tapeA
    exact (held u le_rfl).1.trans (by rw [xExact])
  · rw [actual]
    change out.tapeB=c.tapeB
    exact (held u le_rfl).2.1.trans (by rw [xExact])
  · let rightTicks := ((Bc-1)-c.headB).toNat+1
    have cast1 : Int.ofNat ((Bc-1)-c.headB).toNat=(Bc-1)-c.headB :=
      Int.toNat_of_nonneg (by omega)
    have rightCast : Int.ofNat rightTicks=Int.ofNat ((Bc-1)-c.headB).toNat+1 :=
      (Int.ofNat_add_ofNat _ 1).symm
    have mulEq : (n+2)*m=n*m+2*m := by rw [Nat.add_mul]
    have mulCast : Int.ofNat ((n+2)*m)=Int.ofNat (n*m)+Int.ofNat (2*m) := by
      rw [mulEq]
      exact (Int.ofNat_add_ofNat _ _).symm
    have reserve : Int.ofNat (2*m+1)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (by omega)
    have reserveCast : Int.ofNat (2*m+1)=Int.ofNat (2*m)+1 := (Int.ofNat_add_ofNat _ 1).symm
    rw [reserveCast] at reserve
    have rightBound : rightTicks+1≤n*m := by
      apply Int.ofNat_le.mp
      change Int.ofNat (rightTicks+1)≤Int.ofNat (n*m)
      have billCast : Int.ofNat (rightTicks+1)=Int.ofNat rightTicks+1 :=
        (Int.ofNat_add_ofNat _ 1).symm
      rw [billCast,rightCast,cast1,atB,layout,mulCast]
      omega
    have lowEq : (Bc-1)-1-arithmeticLow=Int.ofNat (u-1) := by omega
    have lowTicks : ((Bc-1)-1-arithmeticLow).toNat+1=u := by
      rw [lowEq]
      change u-1+1=u
      omega
    have bill : paid=rightTicks+1+2*u := by
      dsimp only [paid,d,rightTicks]
      rw [show 1+((Bc-1)-1-arithmeticLow).toNat+1=1+u by omega]
      omega
    have cap : (n+4)*m=n*m+4*m := by rw [Nat.add_mul]
    rw [bill,cap]
    omega

end TwoTapes.Physical.Preparation
