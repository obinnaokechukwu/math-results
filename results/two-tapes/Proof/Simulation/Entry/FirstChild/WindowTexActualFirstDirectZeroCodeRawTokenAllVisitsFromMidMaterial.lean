module
public import WindowTexActualFirstDirectZeroMidMaterial
public import WindowTexActualFirstDirectZeroMidRawTokenMaterial
public import WindowTexOriginalFirstDirectCodeOneOnGuidePlane
public import WindowTexActualCodeOneVisitsExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical carry of the three raw zero flags through the
two real paid code author rows with actual firstness, exterior and visits. -/
theorem texActualFirstDirectZeroCodeRawTokenAllVisitsFromMidMaterial {p h b r : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (S : Table 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (midTime : Nat) (Bc : Int)
    (ownsA ownsB permitCode : Int→Prop) (park : ownsA c.headA)
    (atBc : ownsB Bc) (atPrev : ownsB (Bc-1)) (code : permitCode (Bc-1)) :
    let gr:=texEpochRecordGuidePos hg
    let Q:=run S seed
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    (∀ t<midTime,(Q t).state≠midStop) → (Q midTime).state=midStop →
    (Q midTime).headA=c.headA → (Q midTime).headB=Bc →
    (∀ w,(∀ i≤4,w≠Bc+Int.ofNat i) → (Q midTime).tapeB w=c.tapeB w) →
    (∀ t≤midTime,ownsA (Q t).headA ∧ ownsB (Q t).headB) →
    (let H:=texChildHeaderPackedWriter hd
     let w:=unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB Bc))
     H.token w=false ∧ H.first w=false ∧ H.last w=false) →
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 seed)
    let paid:=midTime+2
    let z:=W paid
    let H:=texChildHeaderPackedWriter hd
    let w:=unitRulerOld hr (stationarySlotOld gr (z.tapeB Bc))
    (H.token w=false ∧ H.first w=false ∧ H.last w=false) ∧
    (∀ t≤paid,ownsA (W t).headA ∧ ownsB (W t).headB) ∧
    ∀ z,z<Bc-1 → (W paid).tapeB z=c.tapeB z := by
  intro gr Q midStop midFirst midMode midA midB midOutside midVisits rawFlags op V W paid z H w
  let f:=phaseSpliceView (0:Fin 3) (Q midTime)
  have fA:f.headA=c.headA := midA
  have fB:f.headB=Bc := midB
  obtain ⟨_,_,_,_,_,_,codeOld,_⟩ :=
    texOriginalFirstDirectCodeOneOnGuidePlane hr gr f rfl Bc fB ownsA ownsB permitCode (fA.symm ▸ park)
      atBc atPrev code
  obtain ⟨codeVisits,codeExterior⟩ :=
    texActualCodeOneVisitsExteriorMaterial hr gr f rfl Bc fB ownsA ownsB permitCode (fA.symm ▸ park)
      atBc atPrev code
  obtain ⟨pre,tail⟩:=runPhaseSpliceAtFirst S op midStop (0:Fin 3)
    seed midTime midMode midFirst
  have finish : z=phaseSpliceNewCfg 10 (run op f 2) := tail 1
  change (∀ w,unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB w))=
    unitRulerOld hr (stationarySlotOld gr (f.tapeB w))) at codeOld
  refine ⟨?_,?_,?_⟩
  · change H.token (unitRulerOld hr (stationarySlotOld gr (z.tapeB Bc)))=false ∧
      H.first (unitRulerOld hr (stationarySlotOld gr (z.tapeB Bc)))=false ∧
      H.last (unitRulerOld hr (stationarySlotOld gr (z.tapeB Bc)))=false
    rw [finish]
    change H.token (unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB Bc)))=false ∧
      H.first (unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB Bc)))=false ∧
      H.last (unitRulerOld hr (stationarySlotOld gr ((run op f 2).tapeB Bc)))=false
    rw [codeOld Bc]
    exact rawFlags

  · intro t ht
    by_cases earlier : t≤midTime
    · have h : W t=phaseSpliceOldCfg 3 (Q t) := pre t earlier
      rw [h]
      exact midVisits t earlier
    · let i:=t-midTime
      have ip : 0<i := by dsimp [i]; omega
      have cap : i≤2 := by dsimp [i,paid] at *; omega
      have h := tail (i-1)
      rw [show i-1+1=i by omega] at h
      have clock : midTime+i=t := by dsimp [i]; omega
      rw [clock] at h
      have actual : W t=phaseSpliceNewCfg 10 (run op f i) := h
      rw [actual]
      exact codeVisits i cap
  · intro w below
    have noCode : w≠Bc-1 := by omega
    have unchanged : f.tapeB w=c.tapeB w := by
      apply midOutside w
      intro i hi
      change w≠Bc+(i:Int)
      omega
    have codeHold : (run op f 2).tapeB w=f.tapeB w := codeExterior w noCode
    change z.tapeB w=c.tapeB w
    rw [finish]
    exact codeHold.trans unchanged


end TwoTapes.Physical.Preparation
