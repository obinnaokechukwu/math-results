module
public import WindowTexActualR6LateBranchThroughCodeThreeMountedMaterial
public import WindowTexOriginalLaterDirectBothMeasuredBranchesWithCustody
public import WindowTexActualLateBranchNineteenMountedPrefixCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine original late decision from physically attained current
slot and original counter. On the same chosen S, actual nonlast
walk reaches short0 at the next allocated A low, or actual last
overflow reaches returned at both original homes. Every paid
prefix is quiet Work on this very S. -/
theorem texActualR6LateBranchThroughCodeThreePrefixFieldsAndNozeroMaterial {q qcore Q p a b raw : Nat}
    (W:TexActualR6CoreWidthsMaterial)
    (hk:0<W.lanes) (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) b) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (loB hiB:Fin b→Bool) (stop:Fin (TexActualSuccessShiftA p a)→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin b→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) b)
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) b) (zero:Fin Q)
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool) (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (entry : c.state=0) (D Bc arithmeticLow : Int)
    (atB : c.headB=D) (span : D≤Bc-1)
    (u j K m : Nat) (pos : 0<u) (width : 0<K*m)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (putFirst putLater : Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed : Configuration 6 (TexActualSuccessShiftA p a) b) (allocated : Configuration q (TexActualSuccessShiftA p a) b)
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (low : Fin (TexActualSuccessShiftA p a) → Bool)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (atA : c.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (c.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA c.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤c.headA ∧ c.headA≤maxA)
    (bRange : Bp≤arithmeticLow ∧ arithmeticLow≤maxB)
    (homeA : Fin (TexActualSuccessShiftA p a) → Bool) (homeB : Fin raw → Bool)
    (aChart : ∀ z,A1≤z → z≤maxA → homeA (c.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (c.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z)
    (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z)
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial qcore W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),
      lift (texActualR6CoreModeMaterial qcore W 1 loc)≠lift (texActualR6ReturnedModeMaterial qcore W)) :
    let _L:=texOriginalFailedSuffixBoundedCountCycle F guide low homeA homeB
    let localSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)))
    let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 1 (50+(11*W.lanes+1)) (texActualR6LateBranchRoomMaterial W)
      (texActualR6LateBranchExitMaterial qcore W) i)
    let seed:=texActualMovingRetagCfgMaterial out localSeed
    let clock:=((Bc-1)-D).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)+2*u
    let homeTime:=(c.headA-A1).toNat+1+((arithmeticLow-Bp).toNat+1)
    j<2^u ∧
    (j+1<2^u → let paid:=clock+(1+K*m);
      (∀ t≤paid,(run S seed t).tapeA=c.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧ (∀ t<paid,(run S seed t).state≠zero)) ∧
    (j+1=2^u → let paid:=clock+homeTime;
      (∀ t≤paid,(run S seed t).tapeA=c.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧ (∀ t<paid,(run S seed t).state≠zero)) := by
  intro L localSeed out seed clock homeTime
  obtain ⟨bound,_holdA,_holdOld,_holdOutside,_marks,more,last⟩:=
    texOriginalLaterDirectBothMeasuredBranchesWithCustody F guide c entry D Bc arithmeticLow atB span
      u j K m pos width high rightChart ruler actualIndex putFirst putLater allocatedSeed allocated guides low readFirst readLater atA guideHeld
      ownsA ownsB counterWrite ownA corridor arith wholeLease A1 Bp maxA maxB aRange bRange homeA homeB aChart bChart aLease bLease
  have measured (paid : Nat) (early : ∀ t<paid,(run L localSeed t).state≠texActualR6LateBranchMoreModeMaterial ∧
      (run L localSeed t).state≠texActualR6LateBranchLastModeMaterial) :
      (∀ t≤paid,(run S seed t).tapeA=c.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (c.tapeB z)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W)) ∧ (∀ t<paid,(run S seed t).state≠zero) := by
    obtain ⟨replay,quiet⟩:=texActualR6LateBranchThroughCodeThreeMountedMaterial W hk C hw ha hA hp F loB hiB guide low homeA stop homeB rest
      lift S zero nonzero covered localSeed paid early
    have held:=texActualLateBranchNineteenMountedPrefixCustodyMaterial F guide low homeA homeB S out localSeed seed paid rfl replay
    refine ⟨held,?_,quiet⟩
    intro t ht bad
    have atMode:=congrArg Configuration.state (replay t ht.le)
    rw [atMode] at bad
    change lift (texActualR6MovingRangeSubRetagMaterial qcore W 1 (50+(11*W.lanes+1))
      (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial qcore W) (run L localSeed t).state)=
        lift (texActualR6ReturnedModeMaterial qcore W) at bad
    have noExit : texActualR6LateBranchExitMaterial qcore W (run L localSeed t).state=none := by
      unfold texActualR6LateBranchExitMaterial
      rw [ite_eq_right (early t ht).1,ite_eq_right (early t ht).2]
    unfold texActualR6MovingRangeSubRetagMaterial at bad
    rw [noExit] at bad
    exact nonreturn _ bad
  refine ⟨bound,?_,?_⟩
  · intro small paid
    obtain ⟨_endpoint,_index,_visits,early⟩:=more small
    exact measured paid early
  · intro exhausted paid
    obtain ⟨_endpoint,_index,_visits,early⟩:=last exhausted
    exact measured paid (fun t ht=>⟨(early t ht).2,(early t ht).1⟩)

end TwoTapes.Physical.Preparation
