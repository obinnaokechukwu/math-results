module
public import WindowTexOriginalHierarchyPhysicalOriginalDescriptionAndInputHomeMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionWidthLoadFirstMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalDescriptionReadyLeftControlMaterial:=TexHierarchyPhysicalDescriptionPrefixControlMaterial⊕Fin 3
abbrev TexHierarchyPhysicalDescriptionWidthControlMaterial:=(Fin 3⊕Fin 4)⊕Fin 3

def texHierarchyPhysicalDescriptionReadyGateMaterial (q : TexHierarchyPhysicalDescriptionReadyLeftControlMaterial):Option TexHierarchyPhysicalDescriptionWidthControlMaterial:=
  match q with
  | .inr st=>if st=2 then some (.inl (.inl 0)) else none
  | _=>none

def texHierarchyPhysicalDescriptionReadyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 4 (TexHierarchyPhysicalDescriptionReadyLeftControlMaterial⊕TexHierarchyPhysicalDescriptionWidthControlMaterial) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalOriginalDescriptionAndInputHomeTableMaterial
    (texHierarchyPhysicalDescriptionWidthLoadTableMaterial (2:Fin 4) 3) texHierarchyPhysicalDescriptionReadyGateMaterial

/-- Actual prefix-copy, original input return, true width
author and fresh delimiter erasure on the copied description.
The exact original table payload is at its actual physical
home and the original input is again at ALL of x. -/
theorem texHierarchyPhysicalDescriptionReadyMaterial (a : Nat) (payload : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 (Fin 3) (Option Bool)) (entry : c.state=0)
    (prefixMarks : ∀ i<a+1+payload.length,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (prefixEnd : c.tape (0,c.heads 0+Int.ofNat (a+1+payload.length))=some false)
    (headerMarks : ∀ i<a,c.tape (0,c.heads 0+Int.ofNat (a+1+payload.length+1)+Int.ofNat i)=some true)
    (headerEnd : c.tape (0,c.heads 0+Int.ofNat (a+1+payload.length+1)+Int.ofNat a)=some false)
    (payloadRead : ∀ i,(hi:i<payload.length) → c.tape (0,c.heads 0+Int.ofNat (a+1+payload.length+1)+Int.ofNat (a+1+i))=some payload[i])
    (homeInput : c.tape (0,c.heads 0-1)=none) (homeCount : c.tape (1,c.heads 1-1)=none)
    (homeWidth : c.tape (3,c.heads 3-1)=none):
    let m:=a+1+payload.length
    let cut:=m+1+1+(m+2)+1+(2*m+2)+1+(2*m+1+2)
    let widthPaid:=a+1+1+(a+2)+1+2
    let paid:=cut+1+widthPaid
    let seed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalDescriptionReadyLeftControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c))
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionReadyTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    out.state=.inr (.inr 2) ∧ out.heads 0=c.heads 0 ∧ out.heads 2=c.heads 2+Int.ofNat (a+1) ∧ out.heads 3=c.heads 3 ∧
    (∀ i<payload.length,out.tape (2,out.heads 2+Int.ofNat i)=payload[i]?) ∧
    out.tape (2,out.heads 2+Int.ofNat payload.length)=none ∧ out.tape (2,out.heads 2-1)=none ∧
    TexHierarchyPhysicalUnaryOperandMaterial out 3 (out.heads 3) a ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalDescriptionReadyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠.inr (.inr 2)):=by
  intro m cut widthPaid paid seed out
  let T:=texHierarchyPhysicalOriginalDescriptionAndInputHomeTableMaterial
  let U:=texHierarchyPhysicalDescriptionWidthLoadTableMaterial (2:Fin 4) 3
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut seed
  have bits : ∀ i<m,∃ b,c.tape (0,c.heads 0+Int.ofNat (m+1)+Int.ofNat i)=some b:=by
    intro i hi
    by_cases leading : i<a
    · exact ⟨true,headerMarks i leading⟩
    · by_cases atEnd : i=a
      · subst i;exact ⟨false,headerEnd⟩
      · let j:=i-(a+1)
        have hj : j<payload.length:=by dsimp [m] at hi;dsimp [j];omega
        have date : a+1+j=i:=by dsimp [j];omega
        exact ⟨payload[j],by rw [←date];exact payloadRead j hj⟩
  obtain ⟨done,heads,source,copied,endMark,keepWidth,first⟩:=
    texHierarchyPhysicalOriginalDescriptionAndInputHomeMaterial m c entry prefixMarks prefixEnd bits homeCount homeInput
  have early : ∀ t<cut,texHierarchyPhysicalDescriptionReadyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr 2:=first t ht
    change texHierarchyPhysicalDescriptionReadyGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalDescriptionReadyGateMaterial,neq]
  have hit : texHierarchyPhysicalDescriptionReadyGateMaterial mid.state=some (.inl (.inl 0)):=by
    rw [show mid.state=.inr 2 from done] <;> rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 4 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have nextHeads : next.heads=c.heads:=heads
  have marks : ∀ i<a,next.tape (2,next.heads 2+Int.ofNat i)=some true:=by
    intro i hi;rw [nextHeads];exact (copied i (by dsimp [m];omega)).trans (headerMarks i hi)
  have delimiter : next.tape (2,next.heads 2+Int.ofNat a)=some false:=by
    rw [nextHeads];exact (copied a (by dsimp [m];omega)).trans headerEnd
  have sentinel : next.tape (3,next.heads 3-1)=none:=by rw [nextHeads];exact (keepWidth _).trans homeWidth
  obtain ⟨term,h2,h3,width,safe,tail,park,echo⟩:=
    texHierarchyPhysicalDescriptionWidthLoadMaterial (2:Fin 4) 3 (by decide) a next rfl marks delimiter sentinel
  have rightFirst:=texHierarchyPhysicalDescriptionWidthLoadFirstMaterial (2:Fin 4) 3 (by decide) a next rfl marks delimiter sentinel
  let rightSeed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalDescriptionWidthControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl next)
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) widthPaid rightSeed
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalDescriptionReadyGateMaterial seed cut widthPaid (.inl (.inl 0)) early hit
  have final2 : final.heads 2=c.heads 2+Int.ofNat (a+1):=h2.trans (congrArg (fun z=>z+Int.ofNat (a+1)) (congrFun nextHeads 2))
  have final3 : final.heads 3=c.heads 3:=h3.trans (congrFun nextHeads 3)
  have out2 : out.heads 2=final.heads 2:=by rw [actual] <;> rfl
  refine ⟨?_,?_,out2.trans final2,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact (park 0 (by decide) (by decide)).trans (congrFun nextHeads 0)
  · rw [actual];exact final3
  · intro i hi
    rw [actual]
    change final.tape (2,final.heads 2+Int.ofNat i)=_
    have near : final.heads 2≤final.heads 2+Int.ofNat i:=by
      have nonneg : 0≤Int.ofNat i:=by simp only [Int.ofNat_eq_natCast];omega
      omega
    rw [tail _ near,final2]
    have date : c.heads 2+Int.ofNat (a+1)+Int.ofNat i=c.heads 2+Int.ofNat (a+1+i):=by
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    rw [date]
    exact (copied (a+1+i) (by dsimp [m];omega)).trans ((payloadRead i hi).trans (List.getElem?_eq_getElem hi).symm)
  · rw [actual]
    change final.tape (2,final.heads 2+Int.ofNat payload.length)=none
    have near : final.heads 2≤final.heads 2+Int.ofNat payload.length:=by
      have nonneg : 0≤Int.ofNat payload.length:=by simp only [Int.ofNat_eq_natCast];omega
      omega
    rw [tail _ near,final2]
    have date : c.heads 2+Int.ofNat (a+1)+Int.ofNat payload.length=c.heads 2+Int.ofNat m:=by
      dsimp [m];simp only [Int.add_assoc]
    rw [date];exact endMark
  · rw [actual];exact safe
  · rw [actual];exact ⟨width.1,width.2.1,width.2.2⟩
  · intro z;rw [actual];exact (echo 0 (by decide) (by decide) z).trans (source z)
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalDescriptionReadyGateMaterial seed cut widthPaid (.inl (.inl 0)) early hit
      (fun st=>st=.inr 2) (fun j hj=>rightFirst j hj) t ht) ⟨.inr 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
