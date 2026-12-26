module
public import WindowTexOriginalHierarchyPhysicalDescriptionCopyMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalPayloadCopyHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalDescriptionPrefixCopyGateMaterial (st : Fin 3⊕Fin 4):Option (Fin 4) :=
  match st with
  | .inr q=>if q=2 then some 0 else none
  | _=>none

def texHierarchyPhysicalDescriptionPrefixCopyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 ((Fin 3⊕Fin 4)⊕Fin 4) (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial (texHierarchyPhysicalPayloadCopyHomeTableMaterial 0 1)
    texHierarchyPhysicalDescriptionCopyTableMaterial texHierarchyPhysicalDescriptionPrefixCopyGateMaterial

/-- The actual unary prefix 1^|e|0 controls copying exactly
the following |e| bits of the original input to the independent
description tape. Its length and copied bits have actually
been read. The original complete input is retained; the
input head ends at the suffix, not at a fabricated address,
and the new description head is restored for parsing. -/
theorem texHierarchyPhysicalDescriptionPrefixCopyMaterial (n : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 3) (Option Bool)) (mode : c.state=0)
    (prefixMarks : ∀ i<n,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (prefixEnd : c.tape (0,c.heads 0+Int.ofNat n)=some false)
    (bits : ∀ i<n,∃ b,c.tape (0,c.heads 0+Int.ofNat (n+1)+Int.ofNat i)=some b)
    (home : c.tape (1,c.heads 1-1)=none) :
    let prefixPaid:=n+1+1+(n+2)
    let paid:=prefixPaid+1+(2*n+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionPrefixCopyTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    out.state=.inr 2 ∧ out.heads 0=c.heads 0+Int.ofNat (2*n+1) ∧ out.heads 1=c.heads 1 ∧ out.heads 2=c.heads 2 ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<n,out.tape (2,c.heads 2+Int.ofNat i)=c.tape (0,c.heads 0+Int.ofNat (n+1)+Int.ofNat i)) ∧
    out.tape (2,c.heads 2+Int.ofNat n)=none ∧
    (∀ z,z<c.heads 2∨c.heads 2+Int.ofNat n<z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionPrefixCopyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))).state≠.inr 2) :=by
  intro prefixPaid paid out
  let T:=texHierarchyPhysicalPayloadCopyHomeTableMaterial (0:Fin 3) 1
  let U:=texHierarchyPhysicalDescriptionCopyTableMaterial
  let seed : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 3⊕Fin 4) (Option Bool):=texHierarchyOrdinaryRetagMaterial Sum.inl c
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) prefixPaid seed
  obtain ⟨done,h0,h1,source,marks,last,sentinel,_exterior,parked,echo,first⟩:=texHierarchyPhysicalPayloadCopyHomeMaterial
    (0:Fin 3) 1 (by decide) n c mode prefixMarks prefixEnd home
  have early : ∀ t<prefixPaid,texHierarchyPhysicalDescriptionPrefixCopyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr 2:=first t ht
    change texHierarchyPhysicalDescriptionPrefixCopyGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr q=>
      have neq : q≠2:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalDescriptionPrefixCopyGateMaterial,neq]
  have hit : texHierarchyPhysicalDescriptionPrefixCopyGateMaterial mid.state=some 0:=by
    have state : mid.state=.inr 2:=done
    rw [state]
    rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 4) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have next0 : next.heads 0=c.heads 0+Int.ofNat (n+1):=h0
  have next1 : next.heads 1=c.heads 1:=h1
  have next2 : next.heads 2=c.heads 2:=parked 2 (by decide) (by decide)
  have data : ∀ i<n,∃ b,next.tape (0,next.heads 0+Int.ofNat i)=some b:=by
    intro i hi
    obtain ⟨b,bit⟩:=bits i hi
    exact ⟨b,(source _).trans (by rw [next0];exact bit)⟩
  obtain ⟨term,end0,end1,end2,held,copied,delimiter,outside,rightFirst⟩:=
    texHierarchyPhysicalDescriptionCopyMeasuredMaterial n next rfl data marks last sentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*n+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalDescriptionPrefixCopyGateMaterial seed prefixPaid (2*n+2) 0 early hit
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual]
    calc
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*n+2) next).heads 0=next.heads 0+Int.ofNat n:=end0
      _=c.heads 0+Int.ofNat (2*n+1):=by rw [next0];simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul,Int.natCast_one];omega
  · rw [actual];exact end1.trans next1
  · rw [actual];exact end2.trans next2
  · intro z;rw [actual];exact (held 0 (by decide) z).trans (source z)
  · intro i hi
    rw [actual,←next2]
    exact (copied i hi).trans ((source _).trans (by rw [next0]))
  · rw [actual,←next2];exact delimiter
  · intro z hz
    rw [actual]
    have unowned : z<next.heads 2∨next.heads 2+Int.ofNat n<z:=by rw [next2];exact hz
    exact (outside z unowned).trans (echo 2 (by decide) (by decide) z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalDescriptionPrefixCopyGateMaterial seed prefixPaid (2*n+2) 0 early hit
      (fun st=>st=2) (fun j hj=>rightFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
