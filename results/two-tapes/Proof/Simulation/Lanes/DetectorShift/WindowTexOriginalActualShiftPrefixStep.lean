module
public import WindowTexOriginalActualShiftPrefixChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual per-lane successor of the causal successful-shift
chart, consuming the exact fixed 73-state measured controller. -/
theorem texOriginalActualShiftPrefixStep {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightControl : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→parentRight x=parentRight y)
    (base x : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m n K : Nat) (used : Fin k→Nat) (mp : 0<m) (fit : used lane≤m)
    (np : 10≤n) (Kp : 8≤K) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (chart : TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base lane.val x)
    (prefixChart : ∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used lane) ∧ shortHigh w=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,let y:=base.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (zeroOutside : ∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (base.tapeB z)=decide (z=Bc-1))
    (wallChart : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T:=texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E lane slotLow shortHigh parentRight highB lowB
    let paid:=texOriginalActualSuccessfulShiftLanePaid W Bc m (used lane)
    let y:=run T x paid
    TexOriginalMeasuredWriteBank T x paid y ownsA ownsB ∧ y.state=texOriginalActualSuccessfulShiftLaneStop ∧
    paid≤(2*n+82)*m ∧
    TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base (lane.val+1) (phaseSpliceView (0:Fin 73) y) := by
  intro T paid y
  have rightFactor (u v : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
      (h:stationarySlotOld (texEpochRecordGuidePos hg) u=stationarySlotOld (texEpochRecordGuidePos hg) v):parentRight u=parentRight v:=
    rightControl u v (congrArg (texEpochMirrorRawControl hp hd hh hr) h)
  have prefixNow (i : Nat) (hi : i<m) :
      let w:=x.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used lane)∧shortHigh w=decide (i+1=m) := by
    dsimp only
    exact ⟨(congrArg Prod.snd (chart.pendingA lane le_rfl _)).trans (prefixChart i hi).1,
      (highRaw _ _ (chart.rawA _)).trans (prefixChart i hi).2⟩
  have bNow (i : Nat) (hi : i<m) :
      let y:=x.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0)∧lowB y=decide (i+1=m) := by
    dsimp only
    have away : W+Int.ofNat (6*m)<signedRulerAddress (Bc-2) .left i := by
      unfold signedRulerAddress
      simp only [Motion.delta,Int.neg_mul,Int.one_mul]
      rw [layout]
      have cap:12*m≤(n+2)*m:=Nat.mul_le_mul_right m (by omega)
      change W+((6*m:Nat):Int)<W+(((n+2)*m:Nat):Int)-2+ -(i:Int)
      omega
    rw [chart.exteriorB _ (Or.inr away)]
    exact bChart i hi
  obtain ⟨measured,mode,aa,bb,emitted,valid,shifted,otherA,otherB,rawB,offB,rawA,leftB,guideB,zero,bound⟩:=
    texOriginalActualSuccessfulShiftLaneMeasured hp hd hh hr hg hA D E lane slotLow shortHigh parentRight highB lowB
      lowOld highOld lowRaw highRaw rightFactor x chart.mode Aj W Bc m (used lane) n K mp fit np Kp chart.atA chart.atB layout prefixNow
      (fun i hi=>(lowRaw _ _ (chart.rawA _)).trans (lowChart i hi)) bNow
      (fun z lo hi=>by rw [chart.exteriorB z (Or.inr lo)]; exact zeroOutside z lo hi)
      (fun z lo hi=>(rightControl _ _ (chart.rawB z)).trans (rightChart z lo hi))
      (fun z lo hi=>(chart.wallB z).trans (wallChart z lo hi))
      (fun z lo hi=>(chart.leftB z).trans (leftChart z lo hi))
      (fun i hi=>(chart.leftB _).trans (savedLeft i hi))
      ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant
  have shiftEq (i : Nat) (hi : i≤6*m) :
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=
      if i≤6*m-used lane then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (x.tapeB (W+Int.ofNat (used lane+i)))) lane
      else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (x.tapeB (W+Int.ofNat (7*m+1)+Int.ofNat (i-(6*m-used lane+1))))) lane).1,false) := shifted i hi
  have neq:(Fin.last k : Fin (k+1))≠lane.castSucc:=by intro eq; have h:=congrArg Fin.val eq; have l:=lane.isLt; change k=lane.val at h; omega
  refine ⟨measured,mode,bound,⟨rfl,aa,bb,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z; exact (rawA z).trans (chart.rawA z)
  · intro z; exact (rawB z).trans (chart.rawB z)
  · intro z h; exact (offB z h).trans (chart.exteriorB z h)
  · intro z; exact (leftB z).trans (chart.leftB z)
  · intro z; exact (guideB z _ neq).trans (chart.wallB z)
  · intro j hj z
    exact (otherA j (by intro eq; subst j; omega) z).trans (chart.pendingA j (by omega) z)
  · intro j hj z
    exact (otherB j (by intro eq; subst j; omega) z).trans (chart.pendingB j (by omega) z)
  · intro j hj i hi
    by_cases eq:j=lane
    · subst j
      exact (emitted i hi).trans (congrArg (fun v=> (v.1,true)) (chart.pendingB lane le_rfl _))
    · exact (otherA j eq _).trans (chart.emitted j (by have ne:j.val≠lane.val:=fun h=>eq (Fin.ext h); omega) i hi)
  · intro j hj i hi
    by_cases eq:j=lane
    · subst j; exact valid i hi
    · exact (congrArg Prod.snd (otherA j eq _)).trans (chart.valid j (by have ne:j.val≠lane.val:=fun h=>eq (Fin.ext h); omega) i hi)
  · intro j hj i hi
    by_cases same:j=lane
    · subst j
      change texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (W+Int.ofNat i))) lane=_
      rw [shiftEq i hi]
      split
      · exact chart.pendingB lane le_rfl _
      · exact congrArg (fun v=>(v.1,false)) (chart.pendingB lane le_rfl _)
    · exact (otherB j same _).trans (chart.shifted j (by have ne:j.val≠lane.val:=fun h=>same (Fin.ext h); omega) i hi)
  · intro j hj z lo hi
    by_cases same:j=lane
    · subst j; exact zero z lo hi
    · have dif:j.castSucc≠lane.castSucc:=by intro eq; apply same; exact Fin.ext (congrArg (fun q : Fin (k+1)=>q.val) eq)
      exact (guideB z _ dif).trans (chart.zero j (by have ne:j.val≠lane.val:=fun h=>same (Fin.ext h); omega) z lo hi)

end TwoTapes.Physical.Preparation
