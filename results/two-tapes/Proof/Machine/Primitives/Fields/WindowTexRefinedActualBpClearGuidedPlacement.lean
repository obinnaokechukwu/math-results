module
public import WindowTexRefinedActualBpClearGuidedRowMaterial
public import WindowTexActualIndependentPhysicalHeadsMaterial
public import WindowTexActualEpochGuidedLocalPlacementProjection
public import WindowTexOriginalFixedGuidePlaneOldRun

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The same actual guided placement after Bp clear has identical
state, A tape and heads to the original raw measured placement
because the original physical drives consult no B symbol. This
requires the genuine guided placement raw row projection, not an
assumed arbitrary new row. It deliberately does not claim full
raw B equality after the actual inner guide write. -/
theorem texRefinedActualBpClearGuidedPlacementHeads {q a b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (raw : Table q a (TexFixedArithFullB p b))
    (guided : Table q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (project : TexEpochGuideRowsProject hg raw guided)
    (independent : TexRefinedPlacementBIndependent raw)
    (c : Configuration q a (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
    let T := texRefinedActualBpClearGuidedRow hg h0 hc hb hp hB hbody hret guided
    let R := run T c
    let old := run raw (texOriginalFixedGuidePlaneOldProject (texEpochRecordGuidePos hg) c)
    ∀ t,(R t).state=(old t).state ∧ (R t).tapeA=(old t).tapeA ∧
      (R t).headA=(old t).headA ∧ (R t).headB=(old t).headB := by
  intro T R old
  let read := stationarySlotOld (h:=TexFixedArithFullB p b) (texEpochRecordGuidePos hg)
  have rows (mode : Fin q) (x : Fin a) (y : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)) :
      let n:=T mode x y; let o:=raw mode x (read y)
      n.state=o.state ∧ n.writeA=o.writeA ∧ n.moveA=o.moveA ∧ n.moveB=o.moveB := by
    have h:=project mode x y
    have st:=congrArg Instruction.state h
    have wr:=congrArg Instruction.writeA h
    have ma:=congrArg Instruction.moveA h
    have mb:=congrArg Instruction.moveB h
    exact ⟨st.symm,wr.symm,ma.symm,mb.symm⟩
  exact texActualIndependentPhysicalHeadsMaterial raw T read c rows independent

end TwoTapes.Physical.Preparation
