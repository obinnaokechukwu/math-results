module
public import WindowTexActualEnlargedFullStartupOuterPlacementAndDepositModesMaterial
public import WindowTexActualR6EnlargedCleanGuidedStartupChartFromModesMaterial
public import WindowTexActualR6EnlargedCleanGuidedMirrorCorridorMaterial
public import WindowTexActualSelectedArithmeticBLeaseFromPlacementMaterial
public import WindowTexActualEnlargedPlacementGuideIntervalChartMaterial
public import WindowTexActualR6EnlargedCleanGuidedDepositChartFromModesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual new enlarged guide writers instantiated on one true
entered raw startup. Exact reached allocator first-hit retained,
along with new indexed W guide chart and whole parent-header
through mirror conjunction uniqueness. No other run is elected. -/
theorem texActualEnlargedFullStartupOuterGuideChartMaterial {q a b r p g logical : Nat} (hg : 0<g)
    (D : (Fin (logical+1)→Bool)≃Fin g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (entry : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (k K s : Nat) (positive : 0<s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let localSeed:=phaseSpliceView (0:Fin 116) entry
    let c:=texActualSelectedOuterStartupProject hg localSeed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let outerSeed:=texActualSelectedFullStartupOuterSeed k K localSeed
    let old:=run (texActualSelectedOuterStartupTable hg rawFull) outerSeed
    let W:=Bp+Int.ofNat (4*L+1)
    let shortLow:=fun (w : Fin (2*TexSelectedAllocatorFullA r a))=>
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld (by decide : 0<2) w)))
    let T:=texActualR6EnlargedCleanGuidedFullStartupMaterial D hg k rawFull shortLow
    let R:=run T outerSeed
    ∃ total,
    (∀ t<total,(old t).state≠texActualSelectedFullStartupRawStop k K) ∧
    (old total).state=texActualSelectedFullStartupRawStop k K ∧
    (∀ t<total,(R t).state≠texActualSelectedFullStartupRawStop k K) ∧
    (R total).state=texActualSelectedFullStartupRawStop k K ∧
    (∀ j≤k,∀ i<m,j*m+i<(k+1)*m-1 →
      let z:=W+Int.ofNat (j*m+i)
      texEpochRecordLeftRead hg ((R total).tapeB z)=decide (j=0 ∧ i=0) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R total).tapeB z) l=decide (l=Fin.last logical ∧ j=6 ∧ i=0)) ∧
      texEpochMirrorHighMarker D hg ((R total).tapeB z)=false) ∧
    (∀ z,c.headB≤z→z≤Bc-2→texEpochMirrorHighMarker D hg ((R total).tapeB z)=decide (z=Bc-2)) ∧
    (∀ z,W≤z→z<B0→
      texEpochRecordLeftRead hg ((R total).tapeB z)=decide (z=W) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R total).tapeB z) l=
        decide (l=Fin.last logical ∧ z=W+Int.ofNat (6*m))) ∧
      texEpochMirrorHighMarker D hg ((R total).tapeB z)=false) ∧
    (∀ i<m,let z:=B0+Int.ofNat i
      texEpochRecordLeftRead hg ((R total).tapeB z)=decide (i+1=m) ∧
      (∀ l,texEpochLaneGuideRead D hg ((R total).tapeB z) l=
        (decide (l=Fin.last logical)&&decide (i+1=m))) ∧
      texEpochMirrorHighMarker D hg ((R total).tapeB z)=decide (i+1=m)) := by
  intro base localSeed c raw U L e u m Bp B0 Bc _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant rawFull outerSeed old W shortLow T R
  obtain ⟨total,beginShort,timeFit,earlier,hit,beforeShort,forwardShort,reverseShort,_startB,atCut,pre,dep,post⟩:=
    texActualEnlargedFullStartupOuterPlacementAndDepositModesMaterial hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let cut:=beginShort+(k+1)*(m+m)
  have newFirst:=texActualR6EnlargedCleanGuidedFullStartupFirstStopMaterial D hg k rawFull shortLow outerSeed
    (texActualSelectedFullStartupRawStop k K) total earlier hit
  have B0Eq : B0=W+Int.ofNat ((k+1)*m-1) := by
    unfold B0 W
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have mp : 0<m := Nat.two_pow_pos e
  have aligned : B0+Int.ofNat (m-1)=Bc-2 :=
    (texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB corridor deposit author).2.2.symm
  have startB : (old 0).headB≤c.headB := le_rfl
  have newChart:=texActualR6EnlargedCleanGuidedStartupChartFromModesMaterial D hg k rawFull shortLow outerSeed W m beginShort total mp timeFit
    beforeShort forwardShort reverseShort pre
    (by intro i hi; rw [←B0Eq]; exact dep i hi) post
  have mirrorChart:=texActualR6EnlargedCleanGuidedMirrorCorridorMaterial D hg k rawFull shortLow outerSeed
    cut m total c.headB B0 Bc mp timeFit aligned startB atCut pre
    (fun i hi=>(dep i hi).1) (fun i hi=>(dep i hi).2) post
  have interval:=texActualEnlargedPlacementGuideIntervalChartMaterial D hg ((R total).tapeB) W k m mp newChart
  have depositChart:=texActualR6EnlargedCleanGuidedDepositChartFromModesMaterial D hg k rawFull shortLow outerSeed
    B0 m cut total timeFit pre dep post
  refine ⟨total,earlier,hit,newFirst.1,newFirst.2,newChart,mirrorChart,?_,depositChart⟩
  intro z lo hi
  exact interval z lo (by rw [←B0Eq]; exact hi)

end TwoTapes.Physical.Preparation
