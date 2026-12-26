module
public import WindowTexActualR6MovingFitShiftSuffixMaterial
public import WindowTexActualDetectorAllFitMeasured
public import WindowTexActualDetectorPassedSuccessfulShiftMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Genuine measured all-lane detector and actual successful shift
form one causal physical chain, using the actual reached detector
configuration (not a supplied tested chart). All firstness, clocks,
owned visits, and the next signed W plus emitted A data are proved
from the original physical base and same source child's real run. -/
theorem texActualDetectorToSuccessfulShiftCausalChainMaterial {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (low slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (hA : 0<TexActualDetectorDeepRawA a)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightControl : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→parentRight x=parentRight y)
    (base : Configuration 90 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m n K : Nat) (used head : Fin k→Nat) (mp : 0<m) (fit : ∀ j,used j≤m) (np : 10≤n) (Kp : 8≤K)
    (layout : Bc=W+Int.ofNat ((n+2)*m))
    (headCap : ∀ j,head j≤6*m)
    (entryMode : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (lowFactors : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→low x=low y)
    (ruler : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); low w=decide (i=0) ∧ shortHigh w=decide (i+1=m))
    (mark : ∀ j i,i≤6*m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat i))) j).2=decide (i=head j))
    (passed : texOriginalActualFitPrefixFailed m used head k=false)
    (savedMark : ∀ j i,i<m→(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
      (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).2=decide (i<used j))
    (baseLow : ∀ i≤7*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (baseHigh : ∀ i<m,shortHigh (base.tapeA (Aj+Int.ofNat i))=decide (i+1=m))
    (baseB : ∀ i<m,let y:=base.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (baseZero : ∀ lane : Fin k,∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=false)
    (baseRight : ∀ z,W≤z→z≤Bc-1 →parentRight (base.tapeB z)=decide (z=Bc-1))
    (baseWall : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (baseLeft : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (baseSavedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (center : Fin k→Int) (reverse : Fin k→Bool)
    (entry out : TexActualVirtualRecordMaterial k g)
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor : Nat)
    (rows : List (Fin k→Fin g))
    (actual : texActualVirtualRun source m cursor entry=some (out,rows))
    (oldFit : ∀ j,center j-(m:Int)≤entry.head j ∧ entry.head j≤center j+(m:Int))
    (oldChart : TexActualSignedWindowChartMaterial W m center reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) base out)
    (savedGlyph : ∀ j i,i<used j→
      (texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (base.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat i))) j).1=
        entry.data j (texActualSignedWindowColumnMaterial center reverse m (6*m+1+i) j))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let F:=texActualR6MovingFitBankMaterial hk hp hd hh hr hg D E low shortHigh
    let fitCost:=fun j : Fin k=>texOriginalActualFitLanePaid m (used j)
    let fitPaid:=texActualLaneClockMaterial fitCost k
    let FRun:=run F (texActualFixedLanePrefixSeedMaterial base (k-1))
    let d:=FRun fitPaid
    let tested:=phaseSpliceView (texOriginalActualFitStickyLaunch false) d
    let z:=phaseSpliceView (0:Fin 73) tested
    let L:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB
    let shiftCost:=fun j : Fin k=>texOriginalActualSuccessfulShiftLanePaid W Bc m (used j)
    let shiftPaid:=texActualLaneClockMaterial shiftCost k
    let LRun:=run L (texActualFixedLanePrefixSeedMaterial z (k-1))
    let y:=LRun shiftPaid
    let finish:=phaseSpliceView (0:Fin 73) y
    (∀ t<fitPaid,(FRun t).state≠texActualDetectorAllFitPassStop k∧(FRun t).state≠texActualDetectorAllFitFailStop k) ∧
    d.state=texActualDetectorAllFitPassStop k ∧
    (∀ t≤fitPaid,ownsA (FRun t).headA∧ownsB (FRun t).headB) ∧ fitPaid≤k*(40*m) ∧
    (∀ t<shiftPaid,(LRun t).state≠texOriginalActualAllSuccessfulShiftStop k) ∧
    y.state=texOriginalActualAllSuccessfulShiftStop k ∧
    (∀ t≤shiftPaid,ownsA (LRun t).headA∧ownsB (LRun t).headB) ∧ shiftPaid≤k*((2*n+82)*m) ∧
    TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used z k finish ∧
    TexActualSignedWindowChartMaterial W m (texActualSignedShiftedCenterMaterial center reverse used) reverse
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).1)
      (fun w j=>(texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j).2) finish out ∧
    (∀ j i,i<used j→texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j=
      (out.data j (texActualSignedWindowColumnMaterial center reverse m i j),true)) ∧
    (∀ j i,i<m→(texEpochIncomingSlotDatum hp E (finish.tapeA (Aj+Int.ofNat i)) j).2=decide (i<used j)) := by
  intro F fitCost fitPaid FRun d tested z L shiftCost shiftPaid LRun y finish
  have highFactors (u v : Fin (TexActualSuccessShiftA p a))
      (h : texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp v) : shortHigh u=shortHigh v :=
    highRaw u v (texActualShiftPreparedRawProtectedMaterial hA hp u v h)
  have wall (j : Int) (lo : W+Int.ofNat (6*m)≤j) (hi : j≤W+Int.ofNat (8*m)) :
      texEpochLaneGuideRead D hg (base.tapeB j) (Fin.last k)=decide (j=W+Int.ofNat (6*m)) :=
    baseWall j (by
      have z : (0:Int)≤Int.ofNat (6*m) := Int.ofNat_le.mpr (Nat.zero_le _)
      omega) hi
  have wallChart (i : Nat) (hi : i≤6*m) :
      texEpochLaneGuideRead D hg (base.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m) := by
    have nonnegative : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    have cap : Int.ofNat i≤Int.ofNat (8*m) := Int.ofNat_le.mpr (by omega)
    have h:=baseWall (W+Int.ofNat i) (by omega) (by omega)
    have same : (W+Int.ofNat i=W+Int.ofNat (6*m))↔i=6*m := by
      constructor
      · intro eq
        exact Int.ofNat_inj.mp (Int.add_left_cancel eq)
      · intro eq
        rw [eq]
    exact h.trans (decide_eq_decide.mpr same)
  have left (i : Nat) (hi : i≤6*m) :
      texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat i))=decide (i=0) := by
    have nonnegative : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    have cap : Int.ofNat i≤Int.ofNat (6*m) := Int.ofNat_le.mpr hi
    have h:=baseLeft (W+Int.ofNat i) (by omega) (by omega)
    have same : (W+Int.ofNat i=W)↔i=0 := by
      have rawZero : W+Int.ofNat 0=W := by
        change W+0=W
        exact Int.add_zero W
      constructor
      · intro eq
        exact Int.ofNat_inj.mp (Int.add_left_cancel (eq.trans rawZero.symm))
      · intro eq
        subst i
        exact rawZero
    rw [decide_eq_decide.mpr same] at h
    exact h
  have leaseA (i : Nat) (hi : i<m) : ownsA (Aj+Int.ofNat i)∧writesA (Aj+Int.ofNat i) := by
    refine ⟨wholeLease i ?_,emitGrant i hi⟩
    have hm : m≤K*m := by
      have h:=Nat.mul_le_mul_right m (show 1≤K by omega)
      simpa only [Nat.one_mul] using h
    omega
  have leaseB (j : Int) (lo : W≤j) (hi : j≤W+Int.ofNat (8*m)) : ownsB j := by
    apply bLease j lo
    have h:=Nat.mul_le_mul_right m (show 9≤n+2 by omega)
    have gap : 8*m+1≤(n+2)*m := by
      have h9 : 9*m≤(n+2)*m := h
      omega
    have gapCast : Int.ofNat (8*m+1)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr gap
    have rawAdd : Int.ofNat (8*m+1)=Int.ofNat (8*m)+1 :=
      (Int.ofNat_add_ofNat (8*m) 1).symm
    rw [rawAdd] at gapCast
    omega
  have detected:=texActualDetectorAllFitMeasured (hRaw:=TexActualDetectorDeepRawA a)
    hk hp hd hh hr hg D E low shortHigh lowFactors highFactors Aj W m used head mp fit headCap base entryMode atA atB
    ruler baseSavedLeft savedMark wall wallChart left mark ownsA ownsB writesA writesB leaseA leaseB wGrant
  have passMode : d.state=texActualDetectorAllFitPassStop k := by
    have h:=detected.1
    change d.state=(if texOriginalActualFitPrefixFailed m used head k then texActualDetectorAllFitFailStop k else texActualDetectorAllFitPassStop k) at h
    rw [passed] at h
    exact h
  have completed : TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k tested := by
    have h:=detected.2.2.2.2.2
    change TexActualDetectorFitPrefixChart hp hd hh hr hg D E Aj W m used head base k
      (phaseSpliceView (texOriginalActualFitStickyLaunch (texOriginalActualFitPrefixFailed m used head k)) d) at h
    rw [passed] at h
    exact h
  have shifted:=texActualDetectorPassedSuccessfulShiftMeasuredMaterial hk hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB
    hA lowRaw highRaw rightControl base tested Aj W Bc m n K used head mp fit np Kp layout completed passed
    savedMark baseLow baseHigh baseB baseZero baseRight baseWall baseLeft baseSavedLeft center reverse entry out source cursor rows actual
    oldFit oldChart savedGlyph ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant
  refine ⟨?_,passMode,detected.2.2.1,detected.2.2.2.1,?_⟩
  · intro t ht
    exact ⟨(detected.2.1 t ht).2,(detected.2.1 t ht).1⟩
  · exact shifted.2

end TwoTapes.Physical.Preparation
