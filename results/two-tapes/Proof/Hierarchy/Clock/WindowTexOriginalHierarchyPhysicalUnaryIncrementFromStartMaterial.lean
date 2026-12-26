module
public import WindowTexOriginalHierarchyPhysicalUnarySeekEndMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryAppendHomeMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalUnaryIncrementStartGateMaterial (st : Fin 3):Option (Fin 4⊕Fin 4):=
  if st=1 then some (.inl 0) else none

def texHierarchyPhysicalUnaryIncrementStartTableMaterial {p : Nat} (head : Fin p):
    TexHierarchyOrdinaryTableMaterial p (Fin 3⊕(Fin 4⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnarySeekEndTableMaterial head)
    (texHierarchyPhysicalUnaryAppendHomeTableMaterial head) texHierarchyPhysicalUnaryIncrementStartGateMaterial

/-- Actual unary increment when the operand is initially at
its first physical cell: measured seek to the real delimiter,
actual two paid append rows and bounded home return. The newly
authored n+1 candidate has its physical head back at the same
leftmost address, and all unrelated tapes/heads are preserved. -/
theorem texHierarchyPhysicalUnaryIncrementFromStartMaterial {p : Nat} (head : Fin p) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool))
    (mode : c.state=0)
    (marks : ∀ i<n,c.tape (head,c.heads head+Int.ofNat i)=some true)
    (delimiter : c.tape (head,c.heads head+Int.ofNat n)=some false)
    (sentinel : c.tape (head,c.heads head-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryIncrementStartTableMaterial head))
      (n+1+1+(2+1+(n+1+2))) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr 2) ∧ out.heads head=c.heads head ∧
    (∀ i<n+1,out.tape (head,out.heads head+Int.ofNat i)=some true) ∧ out.tape (head,out.heads head+Int.ofNat (n+1))=some false ∧
    out.tape (head,out.heads head-1)=none ∧
    (∀ i,i≠head → out.heads i=c.heads i) ∧ (∀ i,i≠head → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<n+1+1+(2+1+(n+1+2)),(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalUnaryIncrementStartTableMaterial head))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr 2)) :=by
  intro out
  let T:=texHierarchyPhysicalUnarySeekEndTableMaterial head
  let U:=texHierarchyPhysicalUnaryAppendHomeTableMaterial head
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (n+1) c
  obtain ⟨done,h,held,echo,early⟩:=texHierarchyPhysicalUnarySeekEndMeasuredMaterial head n c mode marks delimiter
  have first : ∀ t<n+1,texHierarchyPhysicalUnaryIncrementStartGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    have state : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=0:=early t ht
    rw [state]
    rfl
  have hit : texHierarchyPhysicalUnaryIncrementStartGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=1:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHead : next.heads head=c.heads head+Int.ofNat n:=h
  have sameTape : next.tape=c.tape:=echo
  have nextMarks : ∀ i<n,next.tape (head,c.heads head+Int.ofNat i)=some true:=by intro i hi;rw [sameTape];exact marks i hi
  have nextEnd : next.tape (head,next.heads head)=some false:=by rw [sameTape,nextHead];exact delimiter
  have nextSentinel : next.tape (head,c.heads head-1)=none:=by rw [sameTape];exact sentinel
  obtain ⟨final,finalHead,finalMarks,finalEnd,finalSentinel,finalParked,finalTape,finalFirst⟩:=
    texHierarchyPhysicalUnaryAppendHomeMaterial head n (c.heads head) next rfl nextHead nextMarks nextEnd nextSentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
       (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
         (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalUnaryIncrementStartGateMaterial c (n+1) (2+1+(n+1+2))
      (.inl 0) first hit
  rw [actual]
  refine ⟨congrArg Sum.inr final,finalHead,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
      (texHierarchyOrdinaryRetagMaterial Sum.inl next)).tape
      (head,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads head+Int.ofNat i)=some true
    rw [finalHead]
    exact finalMarks i hi
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
      (texHierarchyOrdinaryRetagMaterial Sum.inl next)).tape
      (head,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads head+Int.ofNat (n+1))=some false
    rw [finalHead]
    exact finalEnd
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
      (texHierarchyOrdinaryRetagMaterial Sum.inl next)).tape
      (head,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2+1+(n+1+2))
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads head-1)=none
    rw [finalHead]
    exact finalSentinel
  · intro i other
    exact (finalParked i other).trans (held i other)
  · intro i other z
    exact (finalTape i other z).trans (congrFun echo (i,z))
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalUnaryIncrementStartGateMaterial c (n+1) (2+1+(n+1+2))
      (.inl 0) first hit (fun q=>q=.inr 2) (fun j hj=>finalFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
