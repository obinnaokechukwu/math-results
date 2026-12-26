module
public import WindowTexOriginalHierarchyPhysicalLambdaSingletonsMaterial
public import WindowTexOriginalHierarchyPhysicalProductHomeMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalClockSingletonDuplicateGateMaterial (st : Fin 3):Option (Fin 5⊕Fin 4):=
  if st=2 then some (.inl 0) else none

def texHierarchyPhysicalClockSingletonDuplicateTableMaterial :
    TexHierarchyOrdinaryTableMaterial 12 (Fin 3⊕(Fin 5⊕Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalLambdaSingletonsTableMaterial
    (texHierarchyPhysicalProductHomeTableMaterial 0 8 9) texHierarchyPhysicalClockSingletonDuplicateGateMaterial

/-- The actual clock setup authors both singleton lambda
candidates, then uses the first singleton in the actual product
bank to copy the physically present J template to tape 9.
The duplicate J is returned to its first cell. No pre-authored
singleton or duplicate template is assumed. -/
theorem texHierarchyPhysicalClockSingletonDuplicateMaterial (J : Nat) (jp : 0<J)
    (c : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 3) (Option Bool)) (mode : c.state=0)
    (home0 : c.tape (0,c.heads 0-1)=none) (home1 : c.tape (1,c.heads 1-1)=none)
    (Jmarks : ∀ i<J,c.tape (8,c.heads 8+Int.ofNat i)=some true)
    (Jend : c.tape (8,c.heads 8+Int.ofNat J)=some false) (Jhome : c.tape (8,c.heads 8-1)=none)
    (duplicateHome : c.tape (9,c.heads 9-1)=none):
    let copyPaid:=(1*(2*J+3)+1)+1+(1*J+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSingletonDuplicateTableMaterial)
      (2+1+copyPaid) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr 2) ∧ out.heads 0=c.heads 0+1 ∧ out.heads 1=c.heads 1 ∧ out.heads 8=c.heads 8 ∧ out.heads 9=c.heads 9 ∧
    out.tape (0,c.heads 0)=some true ∧ out.tape (0,c.heads 0+1)=some false ∧ out.tape (0,c.heads 0-1)=none ∧
    out.tape (1,c.heads 1)=some true ∧ out.tape (1,c.heads 1+1)=some false ∧ out.tape (1,c.heads 1-1)=none ∧
    (∀ z,out.tape (8,z)=c.tape (8,z)) ∧ (∀ i<J,out.tape (9,out.heads 9+Int.ofNat i)=some true) ∧
    out.tape (9,out.heads 9+Int.ofNat J)=some false ∧ out.tape (9,out.heads 9-1)=none ∧
    (∀ i,i≠0 → i≠1 → i≠8 → i≠9 → out.heads i=c.heads i) ∧
    (∀ i,i≠0 → i≠1 → i≠9 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<2+1+copyPaid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalClockSingletonDuplicateTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr 2)) :=by
  intro copyPaid out
  let T:=texHierarchyPhysicalLambdaSingletonsTableMaterial
  let U:=texHierarchyPhysicalProductHomeTableMaterial (0:Fin 12) 8 9
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 2 c
  obtain ⟨done,heads,candidates,echo,first⟩:=texHierarchyPhysicalLambdaSingletonsMaterial c mode
  have early : ∀ t<2,texHierarchyPhysicalClockSingletonDuplicateGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalClockSingletonDuplicateGateMaterial
    rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalClockSingletonDuplicateGateMaterial mid.state=some (.inl 0):=by
    have st : mid.state=2:=done
    rw [st]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 12 (Fin 5) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHeads : next.heads=c.heads:=heads
  have a0 : next.tape (0,c.heads 0)=some true:=by
    have actual:=candidates 0 (Or.inl rfl) (c.heads 0)
    change next.tape (0,c.heads 0)=_
    rw [show next.tape (0,c.heads 0)=_ from actual]
    have other : c.heads 0≠c.heads 0+1:=by omega
    rw [ite_eq_right other,ite_eq_left rfl]
  have e0 : next.tape (0,c.heads 0+1)=some false:=by
    have actual:=candidates 0 (Or.inl rfl) (c.heads 0+1)
    change next.tape (0,c.heads 0+1)=_
    rw [show next.tape (0,c.heads 0+1)=_ from actual,ite_eq_left rfl]
  have s0 : next.tape (0,c.heads 0-1)=none:=by
    have actual:=candidates 0 (Or.inl rfl) (c.heads 0-1)
    rw [show next.tape (0,c.heads 0-1)=_ from actual]
    have a : c.heads 0-1≠c.heads 0+1:=by omega
    have b : c.heads 0-1≠c.heads 0:=by omega
    rw [ite_eq_right a,ite_eq_right b]
    exact home0
  have a1 : next.tape (1,c.heads 1)=some true:=by
    have actual:=candidates 1 (Or.inr rfl) (c.heads 1)
    rw [show next.tape (1,c.heads 1)=_ from actual]
    have other : c.heads 1≠c.heads 1+1:=by omega
    rw [ite_eq_right other,ite_eq_left rfl]
  have e1 : next.tape (1,c.heads 1+1)=some false:=by
    have actual:=candidates 1 (Or.inr rfl) (c.heads 1+1)
    rw [show next.tape (1,c.heads 1+1)=_ from actual,ite_eq_left rfl]
  have s1 : next.tape (1,c.heads 1-1)=none:=by
    have actual:=candidates 1 (Or.inr rfl) (c.heads 1-1)
    rw [show next.tape (1,c.heads 1-1)=_ from actual]
    have a : c.heads 1-1≠c.heads 1+1:=by omega
    have b : c.heads 1-1≠c.heads 1:=by omega
    rw [ite_eq_right a,ite_eq_right b]
    exact home1
  have oneInput : ∀ i<1,next.tape (0,next.heads 0+Int.ofNat i)=some true:=by
    intro i hi
    have zero : i=0:=by omega
    rw [nextHeads,zero]
    simpa using a0
  have oneEnd : next.tape (0,next.heads 0+Int.ofNat 1)=some false:=by rw [nextHeads];exact e0
  have template : ∀ i<J,next.tape (8,next.heads 8+Int.ofNat i)=some true:=by
    intro i hi
    rw [nextHeads]
    exact (echo 8 (by decide) (by decide) _).trans (Jmarks i hi)
  have templateEnd : next.tape (8,next.heads 8+Int.ofNat J)=some false:=by rw [nextHeads];exact (echo 8 (by decide) (by decide) _).trans Jend
  have templateHome : next.tape (8,next.heads 8-1)=none:=by rw [nextHeads];exact (echo 8 (by decide) (by decide) _).trans Jhome
  have outputHome : next.tape (9,next.heads 9-1)=none:=by rw [nextHeads];exact (echo 9 (by decide) (by decide) _).trans duplicateHome
  obtain ⟨copyDone,copy0,copy8,copy9,old0,old8,copyMarks,copyEnd,copyHome,parked,held,copyFirst⟩:=
    texHierarchyPhysicalProductHomeMaterial (0:Fin 12) 8 9 (by decide) (by decide) (by decide) 1 J jp next rfl
      oneInput oneEnd template templateEnd templateHome outputHome
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) copyPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalClockSingletonDuplicateGateMaterial c 2 copyPaid (.inl 0) early hit
  rw [actual]
  refine ⟨congrArg Sum.inr copyDone,?_,?_,?_,?_,(old0 _).trans a0,(old0 _).trans e0,(old0 _).trans s0,?_,?_,?_,?_,?_,?_,copyHome,?_,?_,?_⟩
  · have exact0 : (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) copyPaid
        (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads 0=next.heads 0+Int.ofNat 1:=copy0
    change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) copyPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)).heads 0=c.heads 0+1
    rw [exact0,nextHeads] <;> rfl
  · exact (parked 1 (by decide) (by decide) (by decide)).trans (congrFun nextHeads 1)
  · exact copy8.trans (congrFun nextHeads 8)
  · exact copy9.trans (congrFun nextHeads 9)
  · exact (held 1 (by decide) (by decide) (by decide) _).trans a1
  · exact (held 1 (by decide) (by decide) (by decide) _).trans e1
  · exact (held 1 (by decide) (by decide) (by decide) _).trans s1
  · intro z
    exact (old8 z).trans (echo 8 (by decide) (by decide) z)
  · intro i hi
    exact copyMarks i (by simpa only [Nat.one_mul] using hi)
  · let reached:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) copyPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)
    have last : reached.tape (9,reached.heads 9+Int.ofNat (1*J))=some false:=copyEnd
    rw [Nat.one_mul] at last
    exact last
  · intro i left middle right last
    exact (parked i left right last).trans (congrFun nextHeads i)
  · intro i left middle other z
    by_cases special : i=8
    · subst i
      exact (old8 z).trans (echo 8 (by decide) (by decide) z)
    · exact (held i left special other z).trans (echo i left middle z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalClockSingletonDuplicateGateMaterial c 2 copyPaid
      (.inl 0) early hit (fun st=>st=.inr 2) (fun j hj=>copyFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
