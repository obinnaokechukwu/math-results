module
public import WindowTexActualR6LateBranchThroughCodeThreePrefixFieldsMaterial
public import WindowTexActualSelectedCodeThreeBranchChartsMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexActualR6LateCodeThreeSelectedPositiveMeasuredMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual code3 attained Aj,D becomes the actual next branch19
seed on the same fixed S. True raw custody yields exact original
right-guide and current physical counter/home observations.
The actual D-start branch clock and quiet Work are reused. -/
theorem texActualR6SelectedLateBranchFromCodeThreePrefixFieldsMaterial {q qcore Q p a b0 hGuide raw : Nat}
    (W:TexActualR6CoreWidthsMaterial) (hk:0<W.lanes)
    (C:TexActualLateCodeThreeBanksMaterial W.lanes (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (hN:0<ConsumedPackedB a) (hg:0<hGuide) (h0:0<2*b0) (hc:0<TexFixedArithBase b0)
    (hb:0<ConsumedPackedB (TexFixedArithBase b0)) (hB:0<TexFixedArithRaw b0)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b0))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b0)))))
    (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a) (hp:0<p)
    (loB hiB:Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Bool) (stop:Fin (TexActualSuccessShiftA p a)→Bool)
    (rest:Fin (texActualR6CoreExtraMaterial W)→Fin (TexActualSuccessShiftA p a)→Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)→Instruction (qcore+texActualR6CoreExtraMaterial W) (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (lift:Fin (qcore+texActualR6CoreExtraMaterial W)→Fin Q) (S:Table Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (zero:Fin Q)
    (F : TexSlotCounterLens (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) raw) (guide : Fin (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0) → Bool) (old : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (reached:Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (atMode:reached.state=lift (texActualR6FailedSuffixLateBranchModeMaterial qcore W))
    (D Bc arithmeticLow : Int)
    (atB : reached.headB=D) (span : D≤Bc-1)
    (headHeld:reached.headA=old.headA)
    (L:Nat) (center:Fin W.lanes→Nat)
    (u j K m : Nat) (pos : 0<u) (width : 0<K*m)
    (high : arithmeticLow+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (old.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := old.tapeB (arithmeticLow+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (actualIndex : texSlotCounterValue u (fun i=>F.digit (old.tapeB (arithmeticLow+Int.ofNat i)))=j)
    (putFirst putLater : Fin (TexActualSuccessShiftA p a) → Bool → Bool → Fin (TexActualSuccessShiftA p a))
    (allocatedSeed : Configuration 6 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0)) (allocated : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))
    (guides : TexFrameSlotsActualPaintedGuides K m putFirst putLater allocatedSeed (2^u) allocated)
    (low : Fin (TexActualSuccessShiftA p a) → Bool)
    (readFirst : ∀ y l h,low (putFirst y l h)=l)
    (readLater : ∀ y l h,low (putLater y l h)=l)
    (atA : old.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)))
    (guideHeld : ∀ z,low (old.tapeA z)=low (allocated.tapeA z))
    (ownsA ownsB counterWrite : Int → Prop) (ownA : ownsA old.headA)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (arithmeticLow+Int.ofNat i) ∧ counterWrite (arithmeticLow+Int.ofNat i))
    (wholeLease : ∀ i<2^u,∀ t<K*m,ownsA (allocatedSeed.headA+Int.ofNat (i*(K*m)+t)))
    (A1 Bp maxA maxB : Int)
    (aRange : A1≤old.headA ∧ old.headA≤maxA)
    (bRange : Bp≤arithmeticLow ∧ arithmeticLow≤maxB)
    (homeA : Fin (TexActualSuccessShiftA p a) → Bool) (homeB : Fin raw → Bool)
    (aChart : ∀ z,A1≤z → z≤maxA → homeA (old.tapeA z)=decide (z=A1))
    (bChart : ∀ z,Bp≤z → z≤maxB → homeB (F.oldWord (old.tapeB z))=decide (z=Bp))
    (aLease : ∀ z,A1≤z → z≤maxA → ownsA z)
    (bLease : ∀ z,Bp≤z → z≤maxB → ownsB z)
    (centerLeft:∀ j,2*m≤center j) (centerRight:∀ j,center j+2*m≤4*L)
    (separate:D+Int.ofNat (4*L)<arithmeticLow)
    (oldA:∀ z,stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (reached.tapeA z))=
      stationaryTaggedSlotOld hp
      (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet (TexActualDetectorDeepRawA a)) hp (old.tapeA z)))
    (controls:∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (reached.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (old.tapeB z)))
    (outerHeld:∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (reached.tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (old.tapeB z))
    (outside:∀ z,(∀ j i,i<4*m+1 → z≠D+Int.ofNat (center j-2*m+i)) → reached.tapeB z=old.tapeB z)
    (guideFactor:∀ w,guide w=decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2)))
    (lowFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → low x=low y)
    (homeAFactor:∀ x y,texActualMovingStageNavReadMaterial hN hw ha hA hp x=
      texActualMovingStageNavReadMaterial hN hw ha hA hp y → homeA x=homeA y)
    (homeBFactor:∀ x y,texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld (texEpochRecordGuidePos hg) y) →
      stationarySlotPayload (texEpochRecordGuidePos hg) x=stationarySlotPayload (texEpochRecordGuidePos hg) y →
      homeB (F.oldWord x)=homeB (F.oldWord y))
    (nonzero:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),lift (texActualR6CoreModeMaterial qcore W 1 loc)≠zero)
    (covered:∀ (loc:Fin (texActualR6CoreRangeWidthMaterial W 1)) x y,
      let cm:=texActualR6CoreModeMaterial qcore W 1 loc
      let z:=texActualR6RangeExtraIndexMaterial W 1 loc
      let row:=texActualR6LateCodeThreeRangeOneDirectMaterial W hk C (texActualR6FailedLateContinuationDirectMaterial W hw ha hA hp F loB hiB guide low homeA stop homeB rest) z x y
      S (lift cm) x y=⟨lift row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (nonreturn:∀ loc:Fin (texActualR6CoreRangeWidthMaterial W 1),
      lift (texActualR6CoreModeMaterial qcore W 1 loc)≠lift (texActualR6ReturnedModeMaterial qcore W)) :
    let seed:=reached
    let clock:=((Bc-1)-D).toNat+1+(1+((Bc-1)-1-arithmeticLow).toNat+1)+2*u
    let homeTime:=(reached.headA-A1).toNat+1+((arithmeticLow-Bp).toNat+1)
    j<2^u ∧
    (j+1<2^u → let paid:=clock+(1+K*m);
      (∀ t≤paid,(run S seed t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W))) ∧
    (j+1=2^u → let paid:=clock+homeTime;
      (∀ t≤paid,(run S seed t).tapeA=reached.tapeA ∧ ∀ z,F.oldWord ((run S seed t).tapeB z)=F.oldWord (reached.tapeB z)) ∧
      (∀ t<paid,(run S seed t).state≠lift (texActualR6ReturnedModeMaterial qcore W))) := by
  intro seed clock homeTime
  have origChart (z:Int) (lo:D≤z) (hi:z≤Bc-1) :
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old.tapeB z)=(1:Fin 2))=decide (z=Bc-1) :=
    (guideFactor _).symm.trans (rightChart z lo hi)
  obtain ⟨navHeld,arithHeld,rightNow,counterHeld⟩:=
    texActualSelectedCodeThreeBranchChartsMaterial hN hw ha hA hp hg h0 hc hb hB hd hh hr old reached
      D Bc arithmeticLow m L u center centerLeft centerRight separate oldA controls outside origChart
  let c:=phaseSpliceView (0:Fin 2) reached
  have atB0:c.headB=D:=atB
  have atA0:c.headA=allocatedSeed.headA+Int.ofNat (j*(K*m)):=headHeld.trans atA
  have guideNow (z:Int) (lo:D≤z) (hi:z≤Bc-1):guide (c.tapeB z)=decide (z=Bc-1):=
    (guideFactor _).trans (rightNow z lo hi)
  have rulerNow (i:Nat) (hi:i<u):let w:=c.tapeB (arithmeticLow+Int.ofNat i);
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) := by
    have held:c.tapeB (arithmeticLow+Int.ofNat i)=old.tapeB (arithmeticLow+Int.ofNat i):=counterHeld i hi
    change F.lo (c.tapeB (arithmeticLow+Int.ofNat i))=decide (i=0) ∧ F.hi (c.tapeB (arithmeticLow+Int.ofNat i))=decide (i+1=u)
    rw [held]
    exact ruler i hi
  have indexNow:texSlotCounterValue u (fun i=>F.digit (c.tapeB (arithmeticLow+Int.ofNat i)))=j := by
    have digitHeld (i:Nat) (hi:i<u):F.digit (c.tapeB (arithmeticLow+Int.ofNat i))=
        F.digit (old.tapeB (arithmeticLow+Int.ofNat i)) := congrArg F.digit (counterHeld i hi)
    exact (texSlotCounterValueCongr u _ _ digitHeld).trans actualIndex
  have allocatedNow (z:Int):low (c.tapeA z)=low (allocated.tapeA z):=
    (lowFactor _ _ (navHeld z)).trans (guideHeld z)
  have ownNow:ownsA c.headA:=headHeld.symm ▸ ownA
  have rangeNow:A1≤c.headA ∧ c.headA≤maxA:=headHeld.symm ▸ aRange
  have homeANow (z:Int) (lo:A1≤z) (hi:z≤maxA):homeA (c.tapeA z)=decide (z=A1):=
    (homeAFactor _ _ (navHeld z)).trans (aChart z lo hi)
  have homeBNow (z:Int) (lo:Bp≤z) (hi:z≤maxB):homeB (F.oldWord (c.tapeB z))=decide (z=Bp):=
    (homeBFactor _ _ (arithHeld z) (outerHeld z)).trans (bChart z lo hi)
  have actual:=texActualR6LateBranchThroughCodeThreePrefixFieldsMaterial W hk C hw ha hA hp loB hiB stop rest
    lift S zero F guide c rfl D Bc arithmeticLow atB0 span u j K m pos width high guideNow rulerNow indexNow
    putFirst putLater allocatedSeed allocated guides low readFirst readLater atA0 allocatedNow ownsA ownsB counterWrite ownNow
    corridor arith wholeLease A1 Bp maxA maxB rangeNow bRange homeA homeB homeANow homeBNow aLease bLease
    nonzero covered nonreturn
  let localSeed:=phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c)))
  let out:=fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 1 (50+(11*W.lanes+1))
    (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial qcore W) i)
  have seam:texActualMovingRetagCfgMaterial out localSeed=reached := by
    have mode:out localSeed.state=reached.state := by
      rw [atMode]
      change out 0=_
      unfold out texActualR6MovingRangeSubRetagMaterial texActualR6LateBranchExitMaterial
      rw [ite_eq_right (by decide:(0:Fin 19)≠texActualR6LateBranchMoreModeMaterial),
        ite_eq_right (by decide:(0:Fin 19)≠texActualR6LateBranchLastModeMaterial)]
      rw [texActualR6LateBranchEntryMatchesFailedScanMaterial]
    unfold texActualMovingRetagCfgMaterial
    change (⟨out localSeed.state,reached.tapeA,reached.tapeB,reached.headA,reached.headB⟩:
      Configuration Q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize hGuide*TexFixedArithFullB p b0))=reached
    rw [mode]
  have seamExact:texActualMovingRetagCfgMaterial
      (fun i=>lift (texActualR6MovingRangeSubRetagMaterial qcore W 1 (50+(11*W.lanes+1))
        (texActualR6LateBranchRoomMaterial W) (texActualR6LateBranchExitMaterial qcore W) i))
      (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c))))=reached := seam
  have tapeA:c.tapeA=reached.tapeA := rfl
  have tapeB:c.tapeB=reached.tapeB := rfl
  have headA:c.headA=reached.headA := rfl
  simp only [seamExact,tapeA,tapeB,headA] at actual
  simpa only [seed,clock,homeTime] using actual

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The exact selected writer's physical lane data survive the
subsequent actual branch19 counter-only writes. Both copied cells
and every noncopied lane cell in the original stationary window
are transported using actual full-word exterior custody. -/
theorem texActualLateCodeThreeStationaryDatumTransferMaterial {Q p a b r k g:Nat}
    (hp:0<p) (hd:0<2*(p*(UnitRulerB b))) (hh:0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr:0<r)
    (E:Fin p≃TexOriginalLogicalRecord k g)
    (original writer final:Configuration Q a (r*TexOriginalSharedFrameB p b))
    (D ALo:Int) (m L u:Nat) (center:Fin k→Nat)
    (left:∀ j,2*m≤center j) (right:∀ j,center j+2*m≤4*L)
    (separate:D+Int.ofNat (4*L)<ALo) (datum:Nat→Fin p)
    (copied:∀ j i,i<4*m+1→texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (writer.tapeB (D+Int.ofNat (center j-2*m+i)))) j=E (datum i) j)
    (untouched:∀ j z,(∀ i<4*m+1,z≠D+Int.ofNat (center j-2*m+i))→
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (writer.tapeB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (original.tapeB z)) j)
    (counterOnly:∀ z,(∀ i<u,z≠ALo+Int.ofNat i)→final.tapeB z=writer.tapeB z) :
    (∀ j i,i<4*m+1→texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (final.tapeB (D+Int.ofNat (center j-2*m+i)))) j=E (datum i) j) ∧
    (∀ j z,D≤z → z≤D+Int.ofNat (4*L) → (∀ i<4*m+1,z≠D+Int.ofNat (center j-2*m+i))→
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (final.tapeB z)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (original.tapeB z)) j) := by
  have held (z:Int) (hi:z≤D+Int.ofNat (4*L)):final.tapeB z=writer.tapeB z := by
    apply counterOnly
    intro i _
    have nonneg:0≤Int.ofNat i:=Int.natCast_nonneg _
    omega
  refine ⟨?_,?_⟩
  · intro j i hi
    have offset:center j-2*m+i≤4*L := by
      have l:=left j
      have rj:=right j
      omega
    have cast:Int.ofNat (center j-2*m+i)≤Int.ofNat (4*L):=Int.ofNat_le.mpr offset
    rw [held _ (Int.add_le_add_left cast D)]
    exact copied j i hi
  · intro j z _ hi miss
    rw [held z hi]
    exact untouched j z miss

end TwoTapes.Physical.Preparation
