module
public import WindowTexOriginalHierarchyPhysicalMotionDecodeMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalBlockWidthMeasuredMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

def texHierarchyPhysicalBlockMotionGateMaterial (st : Fin 4⊕TwoTapes.StagedDecoder.Motion) : Option (TwoTapes.StagedDecoder.Motion×Fin 3) :=
  match st with
  | .inl _=>none
  | .inr m=>some (m,0)

def texHierarchyPhysicalBlockMotionTableMaterial {p : Nat} (code width work : Fin p) :
    TexHierarchyOrdinaryTableMaterial p ((Fin 4⊕TwoTapes.StagedDecoder.Motion)⊕(TwoTapes.StagedDecoder.Motion×Fin 3)) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalMotionDecodeTableMaterial code)
    (texHierarchyPhysicalBlockWidthTableMaterial width work) texHierarchyPhysicalBlockMotionGateMaterial

/-- Fully physical encoded block motion: the actual payload
motion code is decoded into one of three finite states, the
actual width template drives one neighboring block move, and
both temporary heads are restored. No supplied direction is
used by the fixed table, only by its proof of correctness. -/
theorem texHierarchyPhysicalBlockMotionMaterial {p : Nat} (code width work : Fin p)
    (cw : code≠width) (cu : code≠work) (wu : width≠work)
    (n : Nat) (motion : TwoTapes.StagedDecoder.Motion)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4⊕TwoTapes.StagedDecoder.Motion) (Option Bool)) (mode : c.state=.inl 0)
    (codeMarks : ∀ j<(texActualOriginalMotionFinEquivMaterial motion).val,c.tape (code,c.heads code+Int.ofNat j)=some true)
    (codeEnd : c.tape (code,c.heads code+Int.ofNat (texActualOriginalMotionFinEquivMaterial motion).val)=some false)
    (widthMarks : ∀ j<n,c.tape (width,c.heads width+Int.ofNat j)=some true)
    (widthEnd : c.tape (width,c.heads width+Int.ofNat n)=some false)
    (widthHome : c.tape (width,c.heads width-1)=none) :
    let paid:=texHierarchyPhysicalMotionDecodePaidMaterial motion+1+(2*n+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockMotionTableMaterial code width work))
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (motion,2) ∧ out.heads code=c.heads code ∧ out.heads width=c.heads width ∧
    out.heads work=c.heads work+Int.ofNat n*motion.offset ∧
    (∀ i,i≠width → i≠work → out.heads i=c.heads i) ∧ out.tape=c.tape ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalBlockMotionTableMaterial code width work))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (motion,2)) :=by
  intro paid out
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
  obtain ⟨term,hWidth,hWork,parked,held,rightFirst⟩:=texHierarchyPhysicalBlockWidthMeasuredMaterial width work wu motion n next rfl marks endMark homeMark
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*n+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalBlockMotionGateMaterial c decodePaid (2*n+2) (motion,0) early hit
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact (parked code cw cu).trans (congrFun nextHeads code)
  · rw [actual];exact hWidth.trans (congrFun nextHeads width)
  · rw [actual]
    exact hWork.trans (congrArg (fun h=>h+Int.ofNat n*motion.offset) (congrFun nextHeads work))
  · intro i a b;rw [actual];exact (parked i a b).trans (congrFun nextHeads i)
  · rw [actual];exact held.trans echo
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalBlockMotionGateMaterial c decodePaid (2*n+2) (motion,0) early hit
      (fun st=>st=(motion,2)) (fun j hj=>rightFirst j hj) t ht) ⟨(motion,2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
