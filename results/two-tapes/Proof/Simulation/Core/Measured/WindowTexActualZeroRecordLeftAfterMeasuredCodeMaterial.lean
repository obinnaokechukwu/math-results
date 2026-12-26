module
public import WindowTexActualFirstDirectZeroPreparedCodeFromMeasuredMidMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual code-one two paid rows preserve the outer guide payload, so the carried physical independent RecordLeft bit survives. The precise
same-run midpoint facts are supplied by the measured zero-mid proof. -/
theorem texActualZeroRecordLeftAfterMeasuredCodeMaterial {p h b r : Nat}
    (_hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (S : Table 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (midTime : Nat) (Aj Bc : Int)
    (ownsA ownsB permitCode : Int→Prop) (park : ownsA Aj)
    (atBc : ownsB Bc) (atPrev : ownsB (Bc-1)) (code : permitCode (Bc-1)) :
    let gr:=texEpochRecordGuidePos hg
    let Q:=run S seed
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    ((∀ t<midTime,(Q t).state≠midStop) ∧ (Q midTime).state=midStop ∧
      (Q midTime).headA=Aj ∧ (Q midTime).headB=Bc) →
    (∀ i≤4,texEpochRecordLeftRead hg ((Q midTime).tapeB (Bc+Int.ofNat i))=decide (i=0)) →
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 seed)
    let paid:=midTime+2
    let z:=W paid
    ∀ i≤4,texEpochRecordLeftRead hg (z.tapeB (Bc+Int.ofNat i))=decide (i=0) := by
  intro gr Q midStop mid midRecordLeft op V W paid z
  obtain ⟨midFirst,midMode,midA,midB⟩:=mid
  let f:=phaseSpliceView (0:Fin 3) (Q midTime)
  have fA:f.headA=Aj := midA
  have fB:f.headB=Bc := midB
  obtain ⟨_,_,_,_,_,payload,_,_⟩:=
    texOriginalFirstDirectCodeOneOnGuidePlane hr gr f rfl Bc fB ownsA ownsB permitCode (fA.symm ▸ park)
      atBc atPrev code
  obtain ⟨_,tail⟩:=runPhaseSpliceAtFirst S op midStop (0:Fin 3) seed midTime midMode midFirst
  have finish:z=phaseSpliceNewCfg 10 (run op f 2) := tail 1
  intro i hi
  rw [finish]
  change texEpochRecordLeftRead hg ((run op f 2).tapeB (Bc+Int.ofNat i))=_
  unfold texEpochRecordLeftRead
  rw [payload]
  exact midRecordLeft i hi

end TwoTapes.Physical.Preparation
