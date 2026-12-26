module
public import WindowTexOriginalHierarchyPhysicalProductHomeMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalClockSquareReadyGateMaterial (st : Fin 5⊕Fin 4):Option (Fin 4):=
  if st=.inr 2 then some 0 else none

def texHierarchyPhysicalClockSquareReadyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 ((Fin 5⊕Fin 4)⊕Fin 4) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalProductHomeTableMaterial 9 8 5)
    (texHierarchyPhysicalUnaryHomeTableMaterial 0) texHierarchyPhysicalClockSquareReadyGateMaterial

/-- Physical J² is authored by multiplying the actual duplicate
J on tape 9 by the actual template J on tape 8. Its result tape
5 is restored by the true product return; then the used
singleton candidate head 0 is actually returned to its start.
The other singleton and V tape are untouched. -/
theorem texHierarchyPhysicalClockSquareReadyMaterial (J : Nat) (jp : 0<J) (start0 : Int)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (left : ∀ i<J,c.tape (9,c.heads 9+Int.ofNat i)=some true)
    (leftEnd : c.tape (9,c.heads 9+Int.ofNat J)=some false)
    (right : ∀ i<J,c.tape (8,c.heads 8+Int.ofNat i)=some true)
    (rightEnd : c.tape (8,c.heads 8+Int.ofNat J)=some false) (rightHome : c.tape (8,c.heads 8-1)=none)
    (squareHome : c.tape (5,c.heads 5-1)=none)
    (usedHead : c.heads 0=start0+1) (usedMark : c.tape (0,start0)=some true) (usedHome : c.tape (0,start0-1)=none):
    let squarePaid:=(J*(2*J+3)+1)+1+(J*J+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSquareReadyTableMaterial)
      (squarePaid+1+3) (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr 2 ∧ out.heads 0=start0 ∧ out.heads 5=c.heads 5 ∧
    (∀ i<J*J,out.tape (5,out.heads 5+Int.ofNat i)=some true) ∧
    out.tape (5,out.heads 5+Int.ofNat (J*J))=some false ∧ out.tape (5,out.heads 5-1)=none ∧
    (∀ i,i≠0 → i≠9 → out.heads i=c.heads i) ∧
    (∀ i,i≠5 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<squarePaid+1+3,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSquareReadyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr 2) :=by
  intro squarePaid out
  let T:=texHierarchyPhysicalProductHomeTableMaterial (9:Fin 12) 8 5
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial (0:Fin 12)
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) squarePaid seed
  obtain ⟨done,_h9,h8,h5,tape9,tape8,marks,delimiter,home,parked,echo,first⟩:=
    texHierarchyPhysicalProductHomeMaterial (9:Fin 12) 8 5 (by decide) (by decide) (by decide)
      J J jp c mode left leftEnd right rightEnd rightHome squareHome
  have early : ∀ t<squarePaid,texHierarchyPhysicalClockSquareReadyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    have absent : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state≠.inr 2:=first t ht
    unfold texHierarchyPhysicalClockSquareReadyGateMaterial
    rw [ite_eq_right absent]
  have hit : texHierarchyPhysicalClockSquareReadyGateMaterial mid.state=some 0:=by
    have exactDone : mid.state=.inr 2:=done
    rw [exactDone]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have head0 : next.heads 0=start0+Int.ofNat 1:=(parked 0 (by decide) (by decide) (by decide)).trans usedHead
  have mark0 : ∀ i<1,next.tape (0,start0+Int.ofNat i)=some true:=by
    intro i hi
    have zero : i=0:=by omega
    rw [zero]
    exact (echo 0 (by decide) (by decide) (by decide) _).trans (by simpa using usedMark)
  have blank0 : next.tape (0,start0-1)=none:=(echo 0 (by decide) (by decide) (by decide) _).trans usedHome
  obtain ⟨homeDone,homeHead,homeParked,homeTape,homeFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial (0:Fin 12) 1 start0 next rfl head0 mark0 blank0
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) 3 next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockSquareReadyGateMaterial seed squarePaid 3 0 early hit
  have final5 : out.heads 5=c.heads 5:=by rw [actual];exact (homeParked 5 (by decide)).trans h5
  have held : out.tape=mid.tape:=by rw [actual];exact homeTape
  refine ⟨?_,?_,final5,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr homeDone
  · rw [actual];exact homeHead
  · intro j hj
    rw [held,final5]
    have mark : mid.tape (5,mid.heads 5+Int.ofNat j)=some true:=marks j hj
    rw [h5] at mark
    exact mark
  · rw [held,final5]
    have last : mid.tape (5,mid.heads 5+Int.ofNat (J*J))=some false:=delimiter
    rw [h5] at last
    exact last
  · rw [held,final5]
    have last : mid.tape (5,mid.heads 5-1)=none:=home
    rw [h5] at last
    exact last
  · intro i not0 not9
    rw [actual]
    by_cases selected8 : i=8
    · subst i;exact (homeParked 8 (by decide)).trans h8
    · by_cases selected5 : i=5
      · subst i;exact (homeParked 5 (by decide)).trans h5
      · exact (homeParked i not0).trans (parked i not9 selected8 selected5)
  · intro i not5 z
    rw [held]
    by_cases is9 : i=9
    · subst i;exact tape9 z
    · by_cases is8 : i=8
      · subst i;exact tape8 z
      · exact echo i is9 is8 not5 z
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockSquareReadyGateMaterial seed squarePaid 3
      0 early hit (fun st=>st=2) (fun j hj=>homeFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
