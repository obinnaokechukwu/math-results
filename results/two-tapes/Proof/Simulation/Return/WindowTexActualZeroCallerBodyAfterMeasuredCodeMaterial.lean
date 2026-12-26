module
public import WindowTexActualFirstDirectZeroPreparedCodeFromMeasuredMidMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual two paid code-one rows mounted at the measured zero midpoint preserve the caller's raw header body. Prior midpoint custody is a true physical word equality, not an assumed guide bit. -/
theorem texActualZeroCallerBodyAfterMeasuredCodeMaterial {p h b r : Nat}
    (hd : 0<2*(p*(UnitRulerB b)))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (S : Table 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (seed : Configuration 10 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (midTime : Nat) (Aj Bc : Int)
    (ownsA ownsB permitCode : Int→Prop) (park : ownsA Aj)
    (atBc : ownsB Bc) (atPrev : ownsB (Bc-1)) (code : permitCode (Bc-1))
    (before : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let gr:=texEpochRecordGuidePos hg
    let Q:=run S seed
    let midStop:=phaseSpliceNewMode 4 (phaseSpliceNewMode 4 (1:Fin 2))
    ((∀ t<midTime,(Q t).state≠midStop) ∧ (Q midTime).state=midStop ∧
      (Q midTime).headA=Aj ∧ (Q midTime).headB=Bc) →
    unitRulerOld hr (stationarySlotOld gr ((Q midTime).tapeB (Bc-1)))=
      unitRulerOld hr (stationarySlotOld gr before) →
    let op:=texOriginalFixedGuidePlaneOldTable gr (texParentFirstDirectAuthor (a:=2*TexOriginalDirectDonorA p h) hr)
    let V:=phaseSpliceTable S op midStop (0:Fin 3)
    let W:=run V (phaseSpliceOldCfg 3 seed)
    let paid:=midTime+2
    let z:=W paid
    texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc-1))))=
      texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr before)) := by
  intro gr Q midStop mid midHeld op V W paid z
  obtain ⟨midFirst,midMode,midA,midB⟩:=mid
  let f:=phaseSpliceView (0:Fin 3) (Q midTime)
  have fA:f.headA=Aj := midA
  have fB:f.headB=Bc := midB
  obtain ⟨_,_,_,_,_,_,held,_⟩:=
    texOriginalFirstDirectCodeOneOnGuidePlane hr gr f rfl Bc fB ownsA ownsB permitCode (fA.symm ▸ park)
      atBc atPrev code
  obtain ⟨_,tail⟩:=runPhaseSpliceAtFirst S op midStop (0:Fin 3) seed midTime midMode midFirst
  have finish:z=phaseSpliceNewCfg 10 (run op f 2) := tail 1
  rw [finish]
  exact congrArg (texHeaderBody hd) ((held (Bc-1)).trans midHeld)

end TwoTapes.Physical.Preparation
