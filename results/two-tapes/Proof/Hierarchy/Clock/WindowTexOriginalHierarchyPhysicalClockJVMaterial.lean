module
public import WindowTexOriginalHierarchyPhysicalUnaryBitLengthMaterial
public import WindowTexOriginalHierarchyPhysicalTwoUnaryHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalBitLengthControlMaterial:=Fin 5⊕(Fin 2⊕Fin 4)

def texHierarchyPhysicalUnaryBitLengthPaidMaterial (n : Nat):Nat:=
  let bits:=1+n.log2
  (texHierarchyPhysicalBinaryCountPaidMaterial n+1)+1+(bits+1+1+(bits+2))

def texHierarchyPhysicalClockJVGateMaterial (st : TexHierarchyPhysicalBitLengthControlMaterial):Option TexHierarchyPhysicalBitLengthControlMaterial:=
  match st with
  | .inr (.inr q)=>if q=2 then some (.inl 0) else none
  | _=>none

def texHierarchyPhysicalClockJVTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (TexHierarchyPhysicalBitLengthControlMaterial⊕TexHierarchyPhysicalBitLengthControlMaterial) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalUnaryBitLengthTableMaterial 6 7 8)
    (texHierarchyPhysicalUnaryBitLengthTableMaterial 8 10 3) texHierarchyPhysicalClockJVGateMaterial

/-- Actual J,V production on a single fixed twelve-tape table.
First the physical unary n is converted to a binary word,
whose actual length is written on tape 8. Then that attained
unary J is counted by the second actual binary length bank,
authoring V on tape 3. Other tracks are preserved; the n and J
heads are at their delimiters, and the V head is at its origin. -/
theorem texHierarchyPhysicalClockJVMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool)) (mode : c.state=0)
    (input : ∀ i<n,c.tape (6,c.heads 6+Int.ofNat i)=some true)
    (delimiter : c.tape (6,c.heads 6+Int.ofNat n)=some false)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none) (homeN : c.tape (7,c.heads 7-1)=none)
    (homeJ : c.tape (8,c.heads 8-1)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none) (homeBinaryJ : c.tape (10,c.heads 10-1)=none)
    (homeV : c.tape (3,c.heads 3-1)=none):
    let J:=1+n.log2
    let V:=1+J.log2
    let paidJ:=texHierarchyPhysicalUnaryBitLengthPaidMaterial n
    let paidV:=texHierarchyPhysicalUnaryBitLengthPaidMaterial J
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockJVTableMaterial)
      (paidJ+1+paidV) (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr (.inr (.inr 2)) ∧ out.heads 6=c.heads 6+Int.ofNat n ∧ out.heads 8=c.heads 8+Int.ofNat J ∧
    out.heads 3=c.heads 3 ∧ (∀ z,out.tape (6,z)=c.tape (6,z)) ∧
    (∀ i<J,out.tape (8,c.heads 8+Int.ofNat i)=some true) ∧ out.tape (8,c.heads 8+Int.ofNat J)=some false ∧ out.tape (8,c.heads 8-1)=none ∧
    (∀ i<V,out.tape (3,c.heads 3+Int.ofNat i)=some true) ∧ out.tape (3,c.heads 3+Int.ofNat V)=some false ∧ out.tape (3,c.heads 3-1)=none ∧
    (∀ i,i≠6 → i≠7 → i≠8 → i≠10 → i≠3 → out.heads i=c.heads i) ∧
    (∀ i,i≠7 → i≠8 → i≠10 → i≠3 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paidJ+1+paidV,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockJVTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr (.inr (.inr 2))) :=by
  intro J V paidJ paidV out
  let T:=texHierarchyPhysicalUnaryBitLengthTableMaterial (6:Fin 12) 7 8
  let U:=texHierarchyPhysicalUnaryBitLengthTableMaterial (8:Fin 12) 10 3
  let seed : TexHierarchyOrdinaryConfigurationMaterial 12 TexHierarchyPhysicalBitLengthControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) paidJ seed
  obtain ⟨done,headN,headJ,source,Jmarks,Jend,Jhome,parked,echo,first⟩:=
    texHierarchyPhysicalUnaryBitLengthMaterial (6:Fin 12) 7 8 (by decide) (by decide) (by decide) n positive c mode
      input delimiter emptyN homeN homeJ
  have early : ∀ t<paidJ,texHierarchyPhysicalClockJVGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr (.inr 2):=first t ht
    change texHierarchyPhysicalClockJVGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr q=>
        have neq : q≠2:=by intro term;exact absent (by rw [eq,term])
        simp [texHierarchyPhysicalClockJVGateMaterial,neq]
  have hit : texHierarchyPhysicalClockJVGateMaterial mid.state=some (.inl 0):=by
    have exactDone : mid.state=.inr (.inr 2):=done
    rw [exactDone]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have next10 : next.heads 10=c.heads 10:=parked 10 (by decide) (by decide) (by decide)
  have next3 : next.heads 3=c.heads 3:=parked 3 (by decide) (by decide) (by decide)
  have blank10 : ∀ i : Nat,next.tape (10,next.heads 10+Int.ofNat i)=none:=by
    intro i
    rw [next10]
    exact (echo 10 (by decide) (by decide) (by decide) _).trans (emptyJ i)
  have home10 : next.tape (10,next.heads 10-1)=none:=by
    rw [next10]
    exact (echo 10 (by decide) (by decide) (by decide) _).trans homeBinaryJ
  have blank3 : next.tape (3,next.heads 3-1)=none:=by
    rw [next3]
    exact (echo 3 (by decide) (by decide) (by decide) _).trans homeV
  have jp : 0<J:=by dsimp [J];omega
  obtain ⟨endMode,endHeadJ,endHeadV,oldJ,Vmarks,Vend,Vhome,endParked,endEcho,endFirst⟩:=
    texHierarchyPhysicalUnaryBitLengthMaterial (8:Fin 12) 10 3 (by decide) (by decide) (by decide) J jp next rfl
      Jmarks Jend blank10 home10 blank3
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) paidV (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockJVGateMaterial seed paidJ paidV (.inl 0) early hit
  have midHeadJ : mid.heads 8=c.heads 8:=headJ
  rw [actual]
  refine ⟨congrArg Sum.inr endMode,?_,?_,endHeadV.trans next3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (endParked 6 (by decide) (by decide) (by decide)).trans headN
  · exact endHeadJ.trans (congrArg (fun z=>z+Int.ofNat J) headJ)
  · intro z
    exact (endEcho 6 (by decide) (by decide) (by decide) z).trans (source z)
  · intro j hj
    have mark : mid.tape (8,mid.heads 8+Int.ofNat j)=some true:=Jmarks j hj
    rw [midHeadJ] at mark
    exact (oldJ _).trans mark
  · have last : mid.tape (8,mid.heads 8+Int.ofNat J)=some false:=Jend
    rw [midHeadJ] at last
    exact (oldJ _).trans last
  · have sentinel : mid.tape (8,mid.heads 8-1)=none:=Jhome
    rw [midHeadJ] at sentinel
    exact (oldJ _).trans sentinel
  · intro j hj
    have atOrigin :=endHeadV.trans next3
    have mark:=Vmarks j hj
    rw [atOrigin] at mark
    exact mark
  · have atOrigin:=endHeadV.trans next3
    rw [atOrigin] at Vend
    exact Vend
  · have atOrigin:=endHeadV.trans next3
    rw [atOrigin] at Vhome
    exact Vhome
  · intro i a b d e f
    exact (endParked i d e f).trans (parked i a b d)
  · intro i a b d e z
    by_cases isInput : i=6
    · subst i
      exact (endEcho 6 (by decide) (by decide) (by decide) z).trans (source z)
    · exact (endEcho i b d e z).trans (echo i isInput a b z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockJVGateMaterial seed paidJ paidV
      (.inl 0) early hit (fun q=>q=.inr (.inr 2)) (fun j hj=>endFirst j hj) t ht) ⟨.inr (.inr 2),impossible,rfl⟩

end TwoTapes.Physical.Preparation
