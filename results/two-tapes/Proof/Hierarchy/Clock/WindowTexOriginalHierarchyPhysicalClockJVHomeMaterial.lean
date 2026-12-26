module
public import WindowTexOriginalHierarchyPhysicalClockJVMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalClockJVControlMaterial:=TexHierarchyPhysicalBitLengthControlMaterial⊕TexHierarchyPhysicalBitLengthControlMaterial

def texHierarchyPhysicalClockJVHomeGateMaterial (st : TexHierarchyPhysicalClockJVControlMaterial):Option (Fin 4⊕Fin 4):=
  match st with
  | .inr (.inr (.inr q))=>if q=2 then some (.inl 0) else none
  | _=>none

def texHierarchyPhysicalClockJVHomeTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalClockJVControlMaterial⊕(Fin 4⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalClockJVTableMaterial
    (texHierarchyPhysicalTwoUnaryHomeTableMaterial 6 8) texHierarchyPhysicalClockJVHomeGateMaterial

/-- Exact physical n,J,V ready operands on one same fixed
twelve-tape program. The actual n and J delimiter heads are
returned by measured home sweeps, and the actual V head was
already returned by its measured writer. The n tape and all
other unused tapes are held. -/
theorem texHierarchyPhysicalClockJVHomeMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false)
    (inputHome : c.tape (6,c.heads 6-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none) (homeN : c.tape (7,c.heads 7-1)=none)
    (homeJ : c.tape (8,c.heads 8-1)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) (homeBinaryJ : c.tape (10,c.heads 10-1)=none)
    (homeV : c.tape (3,c.heads 3-1)=none):
    let J:=1+n.log2
    let V:=1+J.log2
    let jvPaid:=texHierarchyPhysicalUnaryBitLengthPaidMaterial n+1+texHierarchyPhysicalUnaryBitLengthPaidMaterial J
    let homePaid:=n+2+1+(J+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockJVHomeTableMaterial)
      (jvPaid+1+homePaid) (texHierarchyOrdinaryRetagMaterial Sum.inl
        (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))
    out.state=.inr (.inr 2) ∧ out.heads 6=c.heads 6 ∧ out.heads 8=c.heads 8 ∧ out.heads 3=c.heads 3 ∧
    (∀ z,out.tape (6,z)=c.tape (6,z)) ∧
    (∀ i<J,out.tape (8,out.heads 8+Int.ofNat i)=some true) ∧ out.tape (8,out.heads 8+Int.ofNat J)=some false ∧ out.tape (8,out.heads 8-1)=none ∧
    (∀ i<V,out.tape (3,out.heads 3+Int.ofNat i)=some true) ∧ out.tape (3,out.heads 3+Int.ofNat V)=some false ∧ out.tape (3,out.heads 3-1)=none ∧
    (∀ i,i≠7 → i≠10 → out.heads i=c.heads i) ∧
    (∀ i,i≠7 → i≠8 → i≠10 → i≠3 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<jvPaid+1+homePaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockJVHomeTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)))).state≠.inr (.inr 2)) :=by
  intro J V jvPaid homePaid out
  let T:=texHierarchyPhysicalClockJVTableMaterial
  let U:=texHierarchyPhysicalTwoUnaryHomeTableMaterial (6:Fin 12) 8
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalClockJVControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) jvPaid seed
  obtain ⟨done,h6,h8,h3,tape6,Jmarks,Jend,Jhome,Vmarks,Vend,Vhome,parked,echo,first⟩:=
    texHierarchyPhysicalClockJVMaterial n positive c mode input delimiter emptyN homeN homeJ emptyJ homeBinaryJ homeV
  have early : ∀ t<jvPaid,texHierarchyPhysicalClockJVHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr (.inr (.inr 2)):=first t ht
    change texHierarchyPhysicalClockJVHomeGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr middle=>
      cases middle with
      | inl _=>rfl
      | inr tail=>
        cases tail with
        | inl _=>rfl
        | inr q=>
          have neq : q≠2:=by intro same;exact absent (by rw [eq,same])
          simp [texHierarchyPhysicalClockJVHomeGateMaterial,neq]
  have hit : texHierarchyPhysicalClockJVHomeGateMaterial mid.state=some (.inl 0):=by
    have state : mid.state=.inr (.inr (.inr 2)):=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have inputMarks : ∀ i<n,next.tape (6,c.heads 6+Int.ofNat i)=some true:=fun i hi=>(tape6 _).trans (input i hi)
  have inputBlank : next.tape (6,c.heads 6-1)=none:=(tape6 _).trans inputHome
  obtain ⟨homeDone,head6,head8,homeParked,homeTape,homeFirst⟩:=texHierarchyPhysicalTwoUnaryHomeMaterial (6:Fin 12) 8 (by decide)
    n J (c.heads 6) (c.heads 8) next rfl h6 inputMarks inputBlank h8 Jmarks Jhome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) homePaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockJVHomeGateMaterial seed jvPaid homePaid (.inl 0) early hit
  have final6 : out.heads 6=c.heads 6:=by rw [actual];exact head6
  have final8 : out.heads 8=c.heads 8:=by rw [actual];exact head8
  have final3 : out.heads 3=c.heads 3:=by rw [actual];exact (homeParked 3 (by decide) (by decide)).trans h3
  have held : out.tape=mid.tape:=by rw [actual];exact homeTape
  refine ⟨?_,final6,final8,final3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr homeDone
  · intro z;rw [held];exact tape6 z
  · intro i hi;rw [final8,held];exact Jmarks i hi
  · rw [final8,held];exact Jend
  · rw [final8,held];exact Jhome
  · intro i hi;rw [final3,held];exact Vmarks i hi
  · rw [final3,held];exact Vend
  · rw [final3,held];exact Vhome
  · intro i not7 not10
    by_cases at6 : i=6
    · subst i;exact final6
    · by_cases at8 : i=8
      · subst i;exact final8
      · by_cases at3 : i=3
        · subst i;exact final3
        · rw [actual];exact (homeParked i at6 at8).trans (parked i at6 not7 at8 not10 at3)
  · intro i a b d e z
    rw [held];exact echo i a b d e z
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockJVHomeGateMaterial seed jvPaid homePaid
      (.inl 0) early hit (fun q=>q=.inr 2) (fun j hj=>homeFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
