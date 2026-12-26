module
public import WindowTexOriginalHierarchyPhysicalInputClockHomeMaterial
public import WindowTexOriginalHierarchyPhysicalUnaryHomeChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInputClockReadyGateMaterial (q : Fin 4⊕TexHierarchyPhysicalWholeClockControlMaterial):Option (Fin 4) :=
  match q with
  | .inr (.inr (.inr j))=>if j=3 then some 0 else none
  | _=>none

def texHierarchyPhysicalInputClockReadyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 13 ((Fin 4⊕TexHierarchyPhysicalWholeClockControlMaterial)⊕Fin 4) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInputClockTableMaterial
    (texHierarchyPhysicalUnaryHomeTableMaterial 11) texHierarchyPhysicalInputClockReadyGateMaterial

/-- Entire input-driven unary clock prepared at its first true
mark, not its attained rightmost delimiter. This is an actual
one-seam plus nλ+2 physical return, retaining every mark and
the original binary input. -/
theorem texHierarchyPhysicalInputClockReadyMaterial (n : Nat) (positive : 0<n)
    (c : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 4) (Option Bool)) (entry : c.state=0)
    (input : ∀ i<n,c.tape (12,c.heads 12+Int.ofNat i)≠none)
    (inputEnd : c.tape (12,c.heads 12+Int.ofNat n)=none)
    (homes : ∀ j : Fin 13,c.tape (j,c.heads j-1)=none)
    (emptyN : ∀ i : Nat,c.tape (7,c.heads 7+Int.ofNat i)=none)
    (emptyJ : ∀ i : Nat,c.tape (10,c.heads 10+Int.ofNat i)=none):
    let fuel:=n*texHierarchyClockLambdaMaterial n
    let cut:=2*n+2+1+texHierarchyPhysicalWholeClockPaidMaterial n
    let paid:=cut+1+(fuel+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockReadyTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr 2 ∧ out.heads 11=c.heads 11 ∧
    (∀ i≤fuel,out.tape (11,out.heads 11+Int.ofNat i)=some (decide (i<fuel))) ∧
    out.heads 12=c.heads 12 ∧ (∀ z,out.tape (12,z)=c.tape (12,z)) ∧
    paid≤500009*fuel ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputClockReadyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr 2):=by
  intro fuel cut paid out
  let T:=texHierarchyPhysicalInputClockTableMaterial
  let U:=texHierarchyPhysicalUnaryHomeTableMaterial (11:Fin 13)
  let seed : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 4⊕TexHierarchyPhysicalWholeClockControlMaterial) (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut seed
  obtain ⟨done,h11,marks,delimiter,h12,echo,bill,first,home⟩:=
    texHierarchyPhysicalInputClockHomeMaterial n positive c entry input inputEnd homes emptyN emptyJ
  have early : ∀ t<cut,texHierarchyPhysicalInputClockReadyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    change texHierarchyPhysicalInputClockReadyGateMaterial st=none
    have absent : st≠.inr (.inr (.inr 3)):=first t ht
    cases eq : st with
    | inl _=>rfl
    | inr rest=>
      cases rest with
      | inl _=>rfl
      | inr rest=>
        cases rest with
        | inl _=>rfl
        | inr j=>
          have neq : j≠3:=by intro same;exact absent (by rw [eq,same])
          simp [texHierarchyPhysicalInputClockReadyGateMaterial,neq]
  have hit : texHierarchyPhysicalInputClockReadyGateMaterial mid.state=some 0:=by
    rw [show mid.state=.inr (.inr (.inr 3)) from done] <;> rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 13 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  obtain ⟨term,head,park,held,rightFirst⟩:=texHierarchyPhysicalUnaryHomeChartMaterial (11:Fin 13) fuel (c.heads 11)
    next rfl h11 marks home
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (fuel+2) next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInputClockReadyGateMaterial seed cut (fuel+2) 0 early hit
  have clockHead : out.heads 11=c.heads 11:=by rw [actual];exact head
  have sameTape : out.tape=mid.tape:=by rw [actual];exact held
  have fuelPos : 0<fuel:=Nat.mul_pos positive (texHierarchyClockLambdaExactMaterial n).1
  refine ⟨?_,clockHead,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · intro i hi
    rw [clockHead,sameTape]
    by_cases more : i<fuel
    · rw [show decide (i<fuel)=true from decide_eq_true more]
      exact marks i more
    · have eq : i=fuel:=by omega
      subst i
      rw [show decide (fuel<fuel)=false from decide_eq_false (Nat.lt_irrefl _)]
      exact delimiter
  · rw [actual];exact (park 12 (by decide)).trans h12
  · intro z;rw [sameTape];exact echo z
  · have cost : cut≤500005*fuel:=bill
    dsimp only [paid]
    omega
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInputClockReadyGateMaterial seed cut (fuel+2) 0 early hit
      (fun st=>st=2) (fun j hj=>rightFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
