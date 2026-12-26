module
public import WindowTexOriginalHierarchyPhysicalBlockMotionMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalBlockWidthAnyFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texHierarchyPhysicalBlockMotionAnyFirstMaterial {p : Nat} (code width work : Fin p)
    (_cw : code≠width) (_cu : code≠work) (wu : width≠work)
    (n : Nat) (motion : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool)) (mode : c.state=.inl 0)
    (codeMarks : ∀ j<(texActualOriginalMotionFinEquivMaterial motion).val,c.tape (code,c.heads code+Int.ofNat j)=some true)
    (codeEnd : c.tape (code,c.heads code+Int.ofNat (texActualOriginalMotionFinEquivMaterial motion).val)=some false)
    (widthMarks : ∀ j<n,c.tape (width,c.heads width+Int.ofNat j)=some true)
    (widthEnd : c.tape (width,c.heads width+Int.ofNat n)=some false)
    (widthHome : c.tape (width,c.heads width-1)=none) :
    let paid:=texHierarchyPhysicalMotionDecodePaidMaterial motion+1+(2*n+2)
    let _out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockMotionTableMaterial code width work))
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    ∀ t<paid,∀ m : TwoTapes.StagedDecoder.Motion,
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockMotionTableMaterial code width work))
        t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (m,2) :=by
  intro paid _out t ht m impossible
  let T:=texHierarchyPhysicalMotionDecodeTableMaterial code
  let U:=texHierarchyPhysicalBlockWidthTableMaterial width work
  let decodePaid:=texHierarchyPhysicalMotionDecodePaidMaterial motion
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) decodePaid c
  obtain ⟨done,heads,echo,first⟩:=texHierarchyPhysicalMotionDecodeMeasuredMaterial code motion c mode codeMarks codeEnd
  have early : ∀ t<decodePaid,texHierarchyPhysicalBlockMotionGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state
    have absent : ∀ m,st≠.inr m:=first t ht
    change texHierarchyPhysicalBlockMotionGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr m=>exact False.elim (absent m eq)
  have hit : texHierarchyPhysicalBlockMotionGateMaterial mid.state=some (motion,0):=by
    have state : mid.state=.inr motion:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool):=⟨(motion,0),mid.heads,mid.tape⟩
  have nextHeads : next.heads=c.heads:=heads
  have nextTape : next.tape=c.tape:=echo
  have marks : ∀ j<n,next.tape (width,next.heads width+Int.ofNat j)=some true:=by intro j hj;rw [nextTape,nextHeads];exact widthMarks j hj
  have endMark : next.tape (width,next.heads width+Int.ofNat n)=some false:=by rw [nextTape,nextHeads];exact widthEnd
  have homeMark : next.tape (width,next.heads width-1)=none:=by rw [nextTape,nextHeads];exact widthHome
  have rightFirst:=texHierarchyPhysicalBlockWidthAnyFirstMaterial width work wu motion n next rfl marks endMark homeMark
  exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalBlockMotionGateMaterial c decodePaid (2*n+2) (motion,0) early hit
    (fun st=>st.2=2) (fun j hj=>rightFirst j hj) t ht) ⟨(m,2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
