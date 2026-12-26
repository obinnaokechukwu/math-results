module
public import WindowTexOriginalHierarchyPhysicalBlockCopyLiftedMaterial
public import WindowTexOriginalHierarchyPhysicalLambdaFrameMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalBlockCopyGateMaterial (st : Fin 4) : Option (Fin 4) :=
  if st=2 then some 0 else none

def texHierarchyPhysicalReadTwoWorkKeysTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (Fin 4⊕Fin 4) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyTwoHeadLiftTableMaterial (9:Fin 12) 2 (texHierarchyPhysicalBlockCopyTableMaterial 1))
    (texHierarchyTwoHeadLiftTableMaterial (10:Fin 12) 3 (texHierarchyPhysicalBlockCopyTableMaterial 1))
    texHierarchyPhysicalBlockCopyGateMaterial

/-- The actual two encoded working symbols are copied to the
two unary lookup-key counters on the same fixed ordinary
twelve-tape machine. Both work heads and both key heads are
returned, the control key and table are untouched, and the
actual terminal is reached for the first time. -/
theorem texHierarchyPhysicalReadTwoWorkKeysMaterial (m0 m1 : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool)) (mode : c.state=0)
    (marks0 : ∀ i<m0,c.tape (9,c.heads 9+Int.ofNat i)=some true)
    (end0 : c.tape (9,c.heads 9+Int.ofNat m0)≠some true)
    (marks1 : ∀ i<m1,c.tape (10,c.heads 10+Int.ofNat i)=some true)
    (end1 : c.tape (10,c.heads 10+Int.ofNat m1)≠some true)
    (home0 : c.tape (2,c.heads 2-1)=none) (home1 : c.tape (3,c.heads 3-1)=none) :
    let paid:=(2*m0+2)+1+(2*m1+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalReadTwoWorkKeysTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr 2 ∧ out.heads=c.heads ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 2 (c.heads 2) m0 ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 3 (c.heads 3) m1 ∧
    (∀ i,i≠2 → i≠3 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalReadTwoWorkKeysTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr 2) :=by
  intro paid out
  let T:=texHierarchyTwoHeadLiftTableMaterial (9:Fin 12) 2 (texHierarchyPhysicalBlockCopyTableMaterial 1)
  let U:=texHierarchyTwoHeadLiftTableMaterial (10:Fin 12) 3 (texHierarchyPhysicalBlockCopyTableMaterial 1)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (2*m0+2) c
  have sentinel0 : c.tape (2,c.heads 2-1)≠some true:=by rw [home0];decide
  obtain ⟨done,hA,_src,copy0,last0,ext0,echo0,first0⟩:=texHierarchyPhysicalBlockCopyLiftedMaterial
    (9:Fin 12) 2 (by decide) 1 m0 c mode marks0 end0 sentinel0
  have early : ∀ t<2*m0+2,texHierarchyPhysicalBlockCopyGateMaterial (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalBlockCopyGateMaterial
    rw [ite_eq_right (first0 t ht)]
  have hit : texHierarchyPhysicalBlockCopyGateMaterial mid.state=some 0:=by
    have state : mid.state=2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have heads : next.heads=c.heads:=hA
  have nextEcho (i : Fin 12) (hi : i≠2) (z : Int) : next.tape (i,z)=c.tape (i,z):=echo0 i hi z
  have secondMarks : ∀ i<m1,next.tape (10,next.heads 10+Int.ofNat i)=some true:=by
    intro i hi;rw [heads];exact (nextEcho 10 (by decide) _).trans (marks1 i hi)
  have secondEnd : next.tape (10,next.heads 10+Int.ofNat m1)≠some true:=by
    rw [heads,nextEcho 10 (by decide)];exact end1
  have secondHome : next.tape (3,next.heads 3-1)≠some true:=by
    rw [heads,nextEcho 3 (by decide),home1]
    decide
  obtain ⟨term,hB,_srcB,copy1,last1,ext1,echo1,first1⟩:=texHierarchyPhysicalBlockCopyLiftedMaterial
    (10:Fin 12) 3 (by decide) 1 m1 next rfl secondMarks secondEnd secondHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*m1+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalBlockCopyGateMaterial c (2*m0+2) (2*m1+2) 0 early hit
  have finalHeads : out.heads=c.heads:=by rw [actual];exact hB.trans heads
  refine ⟨?_,finalHeads,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · refine ⟨?_,?_,?_⟩
    · intro i hi;rw [actual];exact (echo1 2 (by decide) _).trans (copy0 i hi)
    · rw [actual];exact (echo1 2 (by decide) _).trans last0
    · rw [actual]
      have outside : c.heads 2-1<c.heads 2:=by omega
      exact (echo1 2 (by decide) _).trans ((ext0 _ (Or.inl outside)).trans home0)
  · refine ⟨?_,?_,?_⟩
    · intro i hi;rw [actual,←heads];exact copy1 i hi
    · rw [actual,←heads];exact last1
    · rw [actual,←heads]
      have outside : next.heads 3-1<next.heads 3:=by omega
      exact (ext1 _ (Or.inl outside)).trans ((nextEcho 3 (by decide) _).trans (by rw [heads];exact home1))
  · intro i a b z;rw [actual];exact (echo1 i b z).trans (echo0 i a z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalBlockCopyGateMaterial c (2*m0+2) (2*m1+2) 0 early hit
      (fun st=>st=2) (fun j hj=>first1 j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
