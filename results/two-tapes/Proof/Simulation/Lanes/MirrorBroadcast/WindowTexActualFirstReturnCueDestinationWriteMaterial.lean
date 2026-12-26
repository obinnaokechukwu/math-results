module
public import WindowTexActualFirstReturnParentDestinationCueMaterial
public import WindowTexActualFirstReturnParentDestinationLeaseMaterial
public import WindowTexActualFirstReturnSelectedTupleWriteBankMaterial
public import WindowTexActualFirstReturnCueThenTupleFieldsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual cue-bearing destination and selected physical tuple
write, with the old logical entering mark captured before overwrite.
Only the original stationary guide plane and returned tuple data
are authored; the original independent control is held. -/
def texActualFirstReturnCueDestinationWriteTableMaterial {a b p h k g : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (bp token last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)→Bool)
    (mark : Fin (TexOriginalSharedFrameB p b)→Fin k→Bool) (recordEnd : Fin (TexOriginalSharedFrameB p b)→Bool)
    (low : Fin (2*TexSelectedAllocatorFullA p a)→Bool) :=
  let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
  let edge:=fun w=>stationaryTaggedSlotLast (projectA w)
  let data:=fun w=>stationaryTaggedSlotData hp (projectA w)
  phaseSpliceTable (texActualFirstReturnParentDestinationCueTableMaterial hk D hg bp token last mark recordEnd edge low)
    (texActualFirstReturnTupleWriteTableMaterial data edge (texActualFirstReturnTuplePutMaterial hp hd hh hr (texEpochRecordGuidePos hg) E))
    (phaseSpliceNewMode (((3+2)+2)+4) (phaseSpliceNewMode 3 (1:Fin 2))) 0

theorem texActualFirstReturnCueDestinationWriteMeasuredMaterial {a b p h k g : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (token last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (mark : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Fin k→Bool)
    (recordEnd : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (low : Fin (2*TexSelectedAllocatorFullA p a)→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (entry : c.state=0)
    (Bp : Int) (s stationN center d : Nat) (positive : 0<s) (np : 0<stationN) (centerFit : center<stationN)
    (left : Bp≤c.headB-2) (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (rightRoom : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤c.headB-2) :
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let projectA:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texActualFirstReturnSelectedStageAViewMaterial (a:=a) hp (stationarySlotOld (by decide : 0<2) w)
    let n:=2*d+1
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    (∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<stationN,recordEnd (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) →
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) →
    (∀ i<n,stationaryTaggedSlotLast (projectA (c.tapeA (c.headA+Int.ofNat i)))=(if i+1=n then 1 else 0)) →
    (∀ i<n,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    ∀ (ownsA ownsB writesB : Int→Prop),
    (∀ z,c.headA≤z→z≤c.headA+Int.ofNat (2*d) → ownsA z) →
    (∀ z,Bp≤z→z≤c.headB → ownsB z) →
    (∀ i<stationN,ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ writesB (Bp+Int.ofNat s+Int.ofNat i)) →
    (∀ i<n,writesB (Dleft+Int.ofNat i)) →
    let T:=texActualFirstReturnCueDestinationWriteTableMaterial (a:=a) hk D hg hp hd hh hr E bp token last mark recordEnd low
    let start:=phaseSpliceOldCfg 2
      (phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))))
    let destPaid:=((2+((c.headB-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n)
    let paid:=destPaid+n
    let out:=run T start paid
    TexOriginalMeasuredWriteBank T start paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode ((((3+2)+2)+4)+(3+2)) 1 ∧
    out.headA=c.headA+Int.ofNat (2*d) ∧ out.headB=Dhigh ∧ out.tapeA=c.tapeA ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      stationaryTaggedSlotData hp (projectA (c.tapeA (c.headA+Int.ofNat i)))) ∧
    (∀ i<stationN,∀ j : Fin k,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<stationN,texEpochLaneGuideRead D hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) := by
  intro gr bp projectA n Dleft Dhigh guide header endChart markChart edgeChart lowChart ownsA ownsB writesB leaseA leaseB stationLease grant T start destPaid paid out
  let A:=2*TexSelectedAllocatorFullA p a
  let B:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
  let edge:=fun w : Fin A=>stationaryTaggedSlotLast (projectA w)
  let data:=fun w : Fin A=>stationaryTaggedSlotData hp (projectA w)
  let dest:=texActualFirstReturnParentDestinationCueTableMaterial hk D hg bp token last mark recordEnd edge low
  let destSeed:=phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
  let destOut:=run dest destSeed destPaid
  obtain ⟨aOwn,_recordOwn,writeOwn,_leftBound,_highBound⟩:=
    texActualFirstReturnParentDestinationLeaseMaterial c.headA Bp c.headB s center d radius rightRoom ownsA ownsB writesB leaseA leaseB grant
  have stagedEnd:=texActualFirstReturnStagedOddEndMaterial (fun i=>edge (c.tapeA (c.headA+Int.ofNat i))) d edgeChart
  obtain ⟨dBank,dState,dA,dB,dTapeA,dCues,dExtra,dFields,dGrant⟩:=
    texActualFirstReturnParentDestinationCueMeasuredMaterial hk D hg bp token last mark recordEnd edge low c entry
      Bp s stationN center d positive np centerFit left headerRoom radius guide header endChart markChart stagedEnd
      (fun i hi=>lowChart i (Nat.lt_succ_of_le hi)) ownsA ownsB writesB
      (leaseA _ le_rfl (by simp only [Int.ofNat_eq_natCast]; omega)) leaseB aOwn stationLease
  let wSeed:=phaseSpliceView (0:Fin 2) destOut
  let write:=texActualFirstReturnTupleWriteTableMaterial data edge (texActualFirstReturnTuplePutMaterial hp hd hh hr gr E)
  let wOut:=run write wSeed n
  have nPos : 0<n := Nat.succ_pos (2*d)
  have seedA : wSeed.headA=c.headA := dA
  have seedB : wSeed.headB=Dleft := dB
  have seedTapeA : wSeed.tapeA=c.tapeA := dTapeA
  have edgeHeld (i : Nat) (hi : i<n) : edge (wSeed.tapeA (wSeed.headA+Int.ofNat i))=(if i+1=n then 1 else 0) := by
    rw [seedTapeA,seedA]
    exact edgeChart i hi
  have writeLeaseA (i : Nat) (hi : i<n) : ownsA (wSeed.headA+Int.ofNat i) := by
    rw [seedA]
    exact aOwn i (Nat.le_of_lt_succ hi)
  have writeLeaseB (i : Nat) (hi : i<n) : ownsB (wSeed.headB+Int.ofNat i) ∧ writesB (wSeed.headB+Int.ofNat i) := by
    rw [seedB]
    exact writeOwn i hi
  obtain ⟨wBank,wState,wA,wB,wTapeA,wData,wFields,wOutside⟩:=
    texActualFirstReturnSelectedTupleWriteBankMaterial hp hd hh hr gr E n nPos wSeed rfl
      ownsA ownsB writesB writeLeaseA writeLeaseB edgeHeld
  let finish:=phaseSpliceNewCfg 16 wOut
  have packed : TexOriginalMeasuredWriteBank write (phaseSpliceView (0:Fin 2) destOut) n wOut ownsA ownsB := wBank
  have actualDest : TexOriginalMeasuredWriteBank dest destSeed destPaid destOut ownsA ownsB := dBank
  have joined : TexOriginalMeasuredWriteBank (phaseSpliceTable dest write destOut.state 0)
      (phaseSpliceOldCfg 2 destSeed) (destPaid+n) finish ownsA ownsB :=
    @texOriginalMeasuredWriteBankAppend 16 2 A B dest write destSeed destOut 0 wOut destPaid n nPos ownsA ownsB actualDest packed
  have joint : TexOriginalMeasuredWriteBank T start paid finish ownsA ownsB := by
    have st : destOut.state=phaseSpliceNewMode (((3+2)+2)+4) (phaseSpliceNewMode 3 (1:Fin 2)) := dState
    rw [st] at joined
    exact joined
  have endRun : out=finish := joint.atStop
  have wData' (i : Nat) (hi : i<n) :
      texActualFirstReturnBDataMaterial hp hd hh hr gr (wOut.tapeB (Dleft+Int.ofNat i))=
        stationaryTaggedSlotData hp (projectA (c.tapeA (c.headA+Int.ofNat i))) := by
    have h:=wData i hi
    change texActualFirstReturnBDataMaterial hp hd hh hr gr (wOut.tapeB (wSeed.headB+Int.ofNat i))=
      stationaryTaggedSlotData hp (projectA (wSeed.tapeA (wSeed.headA+Int.ofNat i))) at h
    rw [seedB,seedTapeA,seedA] at h
    exact h
  have merged (z : Int) := texActualFirstReturnCueThenTupleFieldsMaterial D hg h0 hc hb hp hB hd hh hr
    (c.tapeB z) (destOut.tapeB z) (wOut.tapeB z) (dFields z).1 (dFields z).2
    (wFields z).2.1 (wFields z).2.2
  refine ⟨endRun.symm ▸ joint,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endRun]
    exact congrArg (phaseSpliceNewMode 16) wState
  · rw [endRun]
    change wOut.headA=c.headA+Int.ofNat (2*d)
    have h : wOut.headA=wSeed.headA+Int.ofNat (n-1) := wA
    rw [seedA] at h
    exact h
  · rw [endRun]
    change wOut.headB=Dhigh
    have h : wOut.headB=wSeed.headB+Int.ofNat (n-1) := wB
    rw [seedB] at h
    exact h
  · rw [endRun]
    exact (show wOut.tapeA=wSeed.tapeA from wTapeA).trans seedTapeA
  · intro i hi
    rw [endRun]
    exact wData' i hi
  · intro i hi j
    rw [endRun]
    exact ((merged (Bp+Int.ofNat s+Int.ofNat i)).1 j.castSucc).trans (dCues i hi j)
  · intro i hi
    rw [endRun]
    exact ((merged (Bp+Int.ofNat s+Int.ofNat i)).1 (Fin.last k)).trans (dExtra i hi)
  · intro z
    rw [endRun]
    have h:=merged z
    exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,congrArg (fun x : Fin 2=>decide (x=1)) h.2.2.2.2⟩
  · intro z no
    rw [endRun]
    have off : ∀ i<n,z≠wSeed.headB+Int.ofNat i := by
      intro i hi eq
      rw [seedB] at eq
      exact no (eq.symm ▸ grant i hi)
    exact (wOutside z off).trans (dGrant z no)

end TwoTapes.Physical.Preparation
