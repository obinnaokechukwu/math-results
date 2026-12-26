module
public import WindowTexActualFirstReturnMirroredShortCapGuideCustodyMaterial
public import WindowTexOriginalActualDetectorFieldPrimitiveCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual physical selected short-cap rebuild with a genuinely
authored mirror on the same real paint-entry tick. The old raw B
is unchanged everywhere; the full B can change only at Bc−2,
where the explicit write grant is required. No extra time. -/
theorem texActualFirstReturnMirroredShortCapMeasuredMaterial {a p b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (loB hiB : Fin b→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (B0 : Int) (m : Nat) (mp : 0<m) (pose : c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (approach : ∀ i≤2,ownsB (c.headB-Int.ofNat i))
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (caller : ∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i))
    (ruler : ∀ i<m,loB (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i)))=decide (i=0) ∧
      hiB (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B0+Int.ofNat i)))=decide (i+1=m))
    (mirrorGrant : writesB (c.headB-2)) :
    let put:=texActualFirstReturnShortCapPutMaterial hp hw ha hA
    let bits:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))
    let low:=fun w=>rulerLowBit (bits w)
    let high:=fun w=>rulerHighBit (bits w)
    let keep:=texActualFirstReturnShortCapProtectedMaterial hp hw ha hA
    let deep:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)
    let T:=texActualFirstReturnMirroredShortCapTableMaterial D hg put loB hiB low
    let seed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c)
    let paid:=2+m+(m+m+2)
    let R:=run T seed
    let out:=R paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤paid,ownsA (R t).headA ∧ writesA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeA z)=keep (c.tapeA z) ∧ deep ((R t).tapeA z)=deep (c.tapeA z)) ∧
    (∀ i<m,low (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ high (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ z,(out.tapeA z≠c.tapeA z) → writesA z) ∧
    (∀ t≤paid,∀ z,stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t≤paid,∀ z,z≠c.headB-2→(R t).tapeB z=c.tapeB z) ∧
    (∀ t≤paid,∀ z,(R t).tapeB z≠c.tapeB z→writesB z) ∧
    texEpochMirrorHighMarker D hg (out.tapeB (c.headB-2))=true ∧
    texEpochRecordLeftRead hg (out.tapeB (c.headB-2))=true ∧
    (∀ j,texEpochLaneGuideRead D hg (out.tapeB (c.headB-2)) j=decide (j=Fin.last k)) ∧ paid≤7*m := by
  intro put bits low high keep deep T seed paid R out
  let gr:=texEpochRecordGuidePos hg
  let c0:=texOriginalFixedGuidePlaneOldProject gr c
  let old:=texActualFirstReturnResetBankMaterial 1 put loB hiB low
  let raw:=run old (phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c0))
  obtain ⟨bank,done,endA,endB,visits,keptFields,chart,grant,cap⟩:=
    texActualFirstReturnShortCapMeasuredMaterial hp ha0 hN hw ha hA loB hiB c0 entry B0 m mp pose ownsA ownsB writesA
      approach leaseA leaseB caller ruler
  have projected (t : Nat) :
      texOriginalFixedGuidePlaneOldProject gr (R t)=raw t :=
    texEpochGuideProjectedRun hg old T (texActualFirstReturnMirroredShortCapProjectsMaterial D hg put loB hiB low) seed t
  have state (t : Nat) : (R t).state=(raw t).state := congrArg Configuration.state (projected t)
  have headA (t : Nat) : (R t).headA=(raw t).headA := congrArg Configuration.headA (projected t)
  have headB (t : Nat) : (R t).headB=(raw t).headB := congrArg Configuration.headB (projected t)
  have tapeA (t : Nat) : (R t).tapeA=(raw t).tapeA := congrArg Configuration.tapeA (projected t)
  have rawB (t : Nat) (ht : t≤paid) (z : Int) :
      stationarySlotOld gr ((R t).tapeB z)=stationarySlotOld gr (c.tapeB z) := by
    have h:=congrArg (fun d : Configuration 12 (2*TexSelectedAllocatorFullA p a) b=>d.tapeB z) (projected t)
    change stationarySlotOld gr ((R t).tapeB z)=(raw t).tapeB z at h
    have same : (raw t).tapeB=c0.tapeB := (visits t ht).1
    rw [same] at h
    exact h
  obtain ⟨side,marker⟩:=texActualFirstReturnMirroredShortCapGuideCustodyMaterial D hg put loB hiB low c entry
  have exterior (t : Nat) (ht : t≤paid) (z : Int) (away : z≠c.headB-2) :
      (R t).tapeB z=c.tapeB z := by
    apply (texEpochActualSlotSplit gr).injective
    exact Prod.ext (rawB t ht z) (side t z away)
  have visits' (t : Nat) (ht : t≤paid) :
      ownsA (R t).headA ∧ writesA (R t).headA ∧ ownsB (R t).headB := by
    rw [headA t,headB t]
    exact (visits t ht).2
  have measured : TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · intro t ht bad
      have rawEq : (raw t).state=(raw paid).state := (state t).symm.trans (bad.trans (state paid))
      exact bank.first t ht rawEq
    · intro t ht
      exact ⟨(visits' t ht).1,(visits' t ht).2.2⟩
  have mirror:=marker paid (by dsimp [paid]; omega)
  refine ⟨measured,(state paid).trans done,(headA paid).trans endA,(headB paid).trans endB,visits',?_,?_,?_,rawB,exterior,?_,mirror.1,mirror.2.1,mirror.2.2,cap⟩
  · intro t ht z
    rw [tapeA t]
    exact keptFields t ht z
  · intro i hi
    change low ((R paid).tapeA (c.headA+Int.ofNat i))=_ ∧ high ((R paid).tapeA (c.headA+Int.ofNat i))=_
    rw [tapeA paid]
    exact chart i hi
  · intro z changed
    apply grant z
    exact fun eq=>changed ((congrFun (tapeA paid) z).trans eq)
  · intro t ht z changed
    by_cases same : z=c.headB-2
    · rw [same]
      exact mirrorGrant
    · exact False.elim (changed (exterior t ht z same))

end TwoTapes.Physical.Preparation
