module
public import WindowTexActualMovingCausalPrefixPacketMaterial
public import WindowTexOriginalActualShiftPrefixChart
public import WindowTexActualDetectorFitPrefixChart
public import WindowTexActualMovingStageObserversMaterial
public import WindowTexCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw
public import WindowTexCounterActualArbitrarySlotDecision
public import WindowTexActualMirrorRawShortShelfHeaderFactorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual measured fit and successful shift keep all arithmetic, short,
raw header and saved marker data outside their W interval. The selected
guide at H is cleared by the attained shift, not inferred from exterior. -/
theorem texActualMovingSuccessfulShiftRawInletCustodyMaterial {q a b p h k g:Nat}
    (ha0:0<a)(hN:0<ConsumedPackedB a)(hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))(hA:0<TexActualDetectorDeepRawA a)
    (h0:0<2*b)(hc:0<TexFixedArithBase b)(hb:0<ConsumedPackedB (TexFixedArithBase b))(hp:0<p)(hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))(hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) (hg:0<h)
    (D:(Fin (k+1)→Bool)≃Fin h)(E:Fin p≃(Fin k→Fin g×Bool))(blank:Fin g)
    (mode:Fin q)(Aj W Bc B0 ALo:Int)(m u e j K paid:Nat)
    (center:Fin k→Int)(reverse:Fin k→Bool)(used head:Fin k→Nat)
    (logicalOut:TexActualVirtualRecordMaterial k g)
    (before resumed start out:Configuration q (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (fitEnd:Configuration 90 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexFixedArithFullB p b))
    (stage:TexActualMovingReturnedPhysicalStageMaterial ha0 hN hw ha hA h0 hc hb hp hB hd hh hr hg D E blank mode true Aj W Bc B0 ALo m u e j K paid center reverse used logicalOut before resumed start)
    (fit:TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head (phaseSpliceView (0:Fin 90) start) k fitEnd)
    (shift:TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used (phaseSpliceView (0:Fin 73) fitEnd) k (phaseSpliceView (0:Fin 73) out))
    (_mp:0<m)
    (shortRoom:∀ i<m,W+Int.ofNat (6*m)<B0+Int.ofNat i∧B0+Int.ofNat i<Bc)
    (arithRoom:∀ i<u,W+Int.ofNat (6*m)<ALo+Int.ofNat i∧ALo+Int.ofNat i<Bc)
    (_savedRoom:W+Int.ofNat (8*m)<Bc):
    let gr:=texEpochRecordGuidePos hg
    let H:=W+Int.ofNat (6*m)
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    let guide:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=(1:Fin 2))
    let bits:=fun w=>unitRulerBits (texFixedSecondBRead hb hp hB hd hr (stationarySlotOld gr w))
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    out.headA=Aj ∧ out.headB=H ∧
    (∀ l:Fin k,∀ z,H≤z→z≤Bc-2→texEpochLaneGuideRead D hg (out.tapeB z) l.castSucc=false) ∧
    (∀ i≤m+1,texEpochRecordLeftRead hg (out.tapeB (H+Int.ofNat i))=decide (i=m+1)) ∧
    (∀ z,H≤z→z≤Bc-1→guide (out.tapeB z)=decide (z=Bc-1)) ∧
    (∀ i<u,let w:=out.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) ∧
    texSlotCounterValue u (fun i=>F.digit (out.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ i<m,let w:=bits (out.tapeB (B0+Int.ofNat i));rulerLowBit w=decide (i=0)∧rulerHighBit w=decide (i+1=m)) ∧
    (∀ z,nav (out.tapeA z)=nav (start.tapeA z)) ∧
    (∀ z,z<W∨H<z → out.tapeB z=start.tapeB z) :=by
  intro gr H F guide bits nav
  have outside (z:Int)(hz:z<W∨H<z):out.tapeB z=start.tapeB z:=
    (shift.exteriorB z hz).trans (fit.outsideB z hz)
  have same (z:Int)(lo:H<z)(hi:z<Bc):out.tapeB z=resumed.tapeB z:=
    (outside z (.inr lo)).trans (stage.off z ⟨hi,.inr lo⟩)
  have left (i:Nat)(hi:i≤m+1):texEpochRecordLeftRead hg (out.tapeB (H+Int.ofNat i))=decide (i=m+1):=by
    have prior:=(stage.resumeSaved rfl).1 i hi
    exact ((shift.leftB _).trans ((fit.leftB _).trans (stage.leftHeld _))).trans prior
  have right (z:Int)(lo:H≤z)(hi:z≤Bc-1):guide (out.tapeB z)=decide (z=Bc-1):=by
    have below:z<Bc:=by omega
    have a:=shift.rawB z
    have b:=congrArg (texEpochMirrorRawControl hp hd hh hr) (fit.rawB z)
    have c:=stage.rawHeld z below
    have fact:=texCanonicalActualAllocatorCounterAndBpFactorThroughMirrorRaw hg h0 hc hb hp hB hd hh hr
      (out.tapeB z) (resumed.tapeB z) (a.trans (b.trans c))
    exact (congrArg (fun t:Fin 2=>decide (t=(1:Fin 2))) fact.2.2.2).trans
      (stage.resumeRight z ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans lo) hi)
  refine ⟨shift.atA,shift.atB,?_,left,right,?_,?_,?_,?_,outside⟩
  · intro l z lo hi
    by_cases hz:z=H
    · subst z
      exact shift.zero l l.isLt _ (Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))) le_rfl
    · have after:H<z:=lt_of_le_of_ne lo (Ne.symm hz)
      rw [outside z (.inr after)]
      have bound:z≤Bc+Int.ofNat e+Int.ofNat (4*m):=by
        have e0:0≤Int.ofNat e:=Int.ofNat_le.mpr (Nat.zero_le _)
        have m0:0≤Int.ofNat (4*m):=Int.ofNat_le.mpr (Nat.zero_le _)
        omega
      exact stage.zeroCues l z ((Int.le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))).trans lo) bound
  · intro i hi
    rw [same _ (arithRoom i hi).1 (arithRoom i hi).2]
    exact stage.resumeArith i hi
  · have heq:∀ i<u,F.digit (out.tapeB (ALo+Int.ofNat i))=F.digit (resumed.tapeB (ALo+Int.ofNat i)):=fun i hi=>congrArg F.digit (same _ (arithRoom i hi).1 (arithRoom i hi).2)
    exact (texSlotCounterValueCongr u _ _ heq).trans stage.resumeIndex
  · intro i hi
    rw [same _ (shortRoom i hi).1 (shortRoom i hi).2]
    exact stage.resumeShort i hi
  · intro z
    have a:nav (out.tapeA z)=nav (fitEnd.tapeA z):=by
      unfold nav texActualMovingStageNavReadMaterial texSelectedAllocatorNavRead texFixedActualOriginalWidthRead texFixedSecondARead
      have h:=shift.rawA z
      change texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) (out.tapeA z))=texPreparedChildRawA hA hp (stationarySlotOld (by decide:0<2) (fitEnd.tapeA z)) at h
      rw [h]
    exact a.trans (texActualMovingStageObserversHeldMaterial hN hw ha hA hp _ _ (fit.keepA z)).2.1

end TwoTapes.Physical.Preparation
