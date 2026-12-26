module
public import WindowTexOriginalHierarchyPhysicalUnaryClockInputMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalConstructibleClockInputGateMaterial (q : Fin 4):Option (Fin 3⊕Fin 4):=
  if q=2 then some (.inl 0) else none

def texHierarchyPhysicalConstructibleClockInputTableMaterial {p : Nat} (s u : Fin p) :=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyTwoHeadLiftTableMaterial s u texHierarchyPhysicalInputLengthTableMaterial)
    (texHierarchyPhysicalUnaryInputHomeTableMaterial u) texHierarchyPhysicalConstructibleClockInputGateMaterial

/-- Genuine uniform binary-input to unary 1^n constructor for
any selected distinct ordinary source and clock-input tapes.
It measures length from the actual input, removes the written
temporary delimiter, restores the real unary head and original
input head, and leaves all other tapes cold. Cost at most 4n+7.
This is the input preparation needed for the manuscript's
arbitrary unary-clock constructibility premise. -/
theorem texHierarchyPhysicalConstructibleClockInputMaterial {p : Nat} (s u : Fin p) (apart : s≠u) (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial p (Fin 4) (Option Bool)) (entry : c.state=0)
    (input : ∀ i<n,c.tape (s,c.heads s+Int.ofNat i)≠none)
    (delimiter : c.tape (s,c.heads s+Int.ofNat n)=none)
    (cold : ∀ z,c.tape (u,z)=none):
    let paid:=2*n+2+1+(n+1+1+(n+2))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalConstructibleClockInputTableMaterial s u))
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inr 2) ∧ out.heads=c.heads ∧
    (∀ z,out.tape (u,z)=if c.heads u≤z ∧ z<c.heads u+Int.ofNat n then some true else none) ∧
    (∀ i,i≠u → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    paid≤4*n+7 ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalConstructibleClockInputTableMaterial s u))
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inr 2)):=by
  intro paid out
  let T:=texHierarchyTwoHeadLiftTableMaterial s u texHierarchyPhysicalInputLengthTableMaterial
  let U:=texHierarchyPhysicalUnaryInputHomeTableMaterial u
  let cut:=2*n+2
  let rightPaid:=n+1+1+(n+2)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
  have home : c.tape (u,c.heads u-1)≠some true:=by rw [cold];decide
  obtain ⟨done,heads,_src,marks,endMark,exterior,echo,first⟩:=
    texHierarchyPhysicalInputLengthLiftedMaterial s u apart n c entry input delimiter home
  have early : ∀ t<cut,texHierarchyPhysicalConstructibleClockInputGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht;unfold texHierarchyPhysicalConstructibleClockInputGateMaterial;rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalConstructibleClockInputGateMaterial mid.state=some (.inl 0):=by
    rw [show mid.state=2 from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial p (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have near : next.heads=c.heads:=heads
  have actualMarks : ∀ i<n,next.tape (u,next.heads u+Int.ofNat i)=some true:=by intro i hi;rw [near];exact marks i hi
  have actualEnd : next.tape (u,next.heads u+Int.ofNat n)=some false:=by rw [near];exact endMark
  have actualLeft : next.tape (u,next.heads u-1)=none:=by
    rw [near]
    exact (exterior _ (Or.inl (by omega))).trans (cold _)
  obtain ⟨term,finalHeads,cell,held,rightFirst⟩:=texHierarchyPhysicalUnaryInputHomeMaterial u n next rfl actualMarks actualEnd actualLeft
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) rightPaid (texHierarchyOrdinaryRetagMaterial Sum.inl next)
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalConstructibleClockInputGateMaterial c cut rightPaid (.inl 0) early hit
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact finalHeads.trans heads
  · intro z
    rw [actual]
    have output : final.tape (u,z)=if z=c.heads u+Int.ofNat n then none else mid.tape (u,z):=by
      have h:=cell z
      rw [near] at h
      exact h
    change final.tape (u,z)=_
    rw [output]
    by_cases atEnd : z=c.heads u+Int.ofNat n
    · rw [ite_eq_left atEnd]
      rw [atEnd,ite_eq_right (by omega)]
    · rw [ite_eq_right atEnd]
      by_cases inside : c.heads u≤z∧z<c.heads u+Int.ofNat n
      · rw [ite_eq_left inside]
        let i:=(z-c.heads u).toNat
        have cast : Int.ofNat i=z-c.heads u:=Int.toNat_of_nonneg (by omega)
        have small : i<n:=by
          have hi : Int.ofNat i<Int.ofNat n:=by rw [cast];omega
          exact Int.ofNat_lt.mp hi
        have addr : z=c.heads u+Int.ofNat i:=by rw [cast];omega
        rw [addr]
        exact marks i small
      · rw [ite_eq_right inside]
        have outOf : z<c.heads u∨c.heads u+Int.ofNat n<z:=by
          by_cases h : z<c.heads u
          · exact Or.inl h
          · right
            have ge : c.heads u≤z:=by omega
            have high : ¬z<c.heads u+Int.ofNat n:=fun zlt=>inside ⟨ge,zlt⟩
            omega
        exact (exterior z outOf).trans (cold z)
  · intro i hi z;rw [actual];exact (held i hi z).trans (echo i hi z)
  · dsimp [paid];omega
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalConstructibleClockInputGateMaterial c cut rightPaid (.inl 0) early hit
      (fun st=>st=.inr 2) (fun j hj=>rightFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
