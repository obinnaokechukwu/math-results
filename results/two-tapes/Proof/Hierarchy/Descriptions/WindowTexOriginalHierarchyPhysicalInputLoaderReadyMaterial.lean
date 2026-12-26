module
public import WindowTexOriginalHierarchyPhysicalInputLoaderFirstMaterial
public import WindowTexOriginalHierarchyPhysicalInputLoaderReturnFirstMaterial
public import WindowTexOriginalHierarchyPhysicalLoadedInputTapeChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalInputLoaderReadyGateMaterial (q : TexHierarchyPhysicalInputBlockControlMaterial⊕Unit):
    Option TexHierarchyPhysicalInputLoaderReturnControlMaterial :=
  match q with
  | .inr _=>some (.inl 0)
  | _=>none

def texHierarchyPhysicalInputLoaderReadyTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 ((TexHierarchyPhysicalInputBlockControlMaterial⊕Unit)⊕TexHierarchyPhysicalInputLoaderReturnControlMaterial) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInputLoaderTableMaterial
    texHierarchyPhysicalInputLoaderReturnTableMaterial texHierarchyPhysicalInputLoaderReadyGateMaterial

/-- Measured full original source load and actual restoration
of both source and encoded work homes, using exactly one real
seam and one real return stroke per input bit. This is the
complete physical encoded input tape for the canonical machine. -/
theorem texHierarchyPhysicalInputLoaderReadyMaterial (a : Nat) (room : 3≤a) (bits : List Bool)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool))
    (entry : c.state=.inl (.inl 0))
    (source : ∀ i,(hi:i<bits.length) → c.tape (0,c.heads 0+Int.ofNat i)=some bits[i])
    (delimiter : c.tape (0,c.heads 0+Int.ofNat bits.length)=none)
    (home : c.tape (0,c.heads 0-1)=none)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a)
    (cold : ∀ z,c.tape (2,z)=none):
    let cut:=bits.length*(4+1+(2*a+2)+1)+1
    let returnPaid:=1+(bits.length*(1+(2*a+2)+1)+1)
    let paid:=cut+1+returnPaid
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReadyTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.inl 2) ∧ out.heads=c.heads ∧
    TexHierarchyPhysicalEncodedTapeMaterial (a:=a) (fun z=>out.tape (2,z)) (c.heads 2)
      (texHierarchyOrdinaryBinaryInputAtMaterial (⟨0,by omega⟩:Fin a) ⟨1,by omega⟩ ⟨2,by omega⟩ bits) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputLoaderReadyTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.inl 2)):=by
  intro cut returnPaid paid out
  let T:=texHierarchyPhysicalInputLoaderTableMaterial
  let U:=texHierarchyPhysicalInputLoaderReturnTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) cut c
  obtain ⟨done,h0,h1,h2,word,ext,echo⟩:=texHierarchyPhysicalInputLoaderWholeMaterial a room bits c entry source delimiter width
  have first:=texHierarchyPhysicalInputLoaderWholeFirstMaterial a room bits c entry source delimiter width
  have early : ∀ t<cut,texHierarchyPhysicalInputLoaderReadyGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state
    have absent : st≠.inr ():=first t ht
    change texHierarchyPhysicalInputLoaderReadyGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr u=>cases u;exact False.elim (absent eq)
  have hit : texHierarchyPhysicalInputLoaderReadyGateMaterial mid.state=some (.inl 0):=by
    rw [show mid.state=.inr () from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalInputLoaderReturnControlMaterial (Option Bool):=⟨.inl 0,mid.heads,mid.tape⟩
  have newBits : ∀ i<bits.length,next.tape (0,c.heads 0+Int.ofNat i)≠none:=by
    intro i hi
    have wordEq : next.tape (0,c.heads 0+Int.ofNat i)=some bits[i]:=
      (echo 0 (by decide) _).trans (source i hi)
    rw [wordEq];exact Option.some_ne_none _
  have newHome : next.tape (0,c.heads 0-1)=none:=(echo 0 (by decide) _).trans home
  have next1 : next.heads 1=c.heads 1:=h1
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 1 (next.heads 1) a:=by
    rw [next1]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 1 (by decide) _).trans (width.1 i hi)
    · exact (echo 1 (by decide) _).trans width.2.1
    · exact (echo 1 (by decide) _).trans width.2.2
  obtain ⟨term,r0,r1,r2,held⟩:=texHierarchyPhysicalInputLoaderReturnMaterial a bits.length (c.heads 0) (c.heads 2)
    next rfl h0 h2 newBits newHome nextWidth
  have rightFirst:=texHierarchyPhysicalInputLoaderReturnFirstMaterial a bits.length (c.heads 0)
    next rfl h0 newBits newHome nextWidth
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) returnPaid next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInputLoaderReadyGateMaterial c cut returnPaid (.inl 0) early hit
  have sameTape : out.tape=mid.tape:=by rw [actual];exact held
  have head : out.heads=c.heads:=by
    funext i
    have casesI : ∀ j:Fin 3,j=0∨j=1∨j=2:=by decide
    rcases casesI i with rfl|rfl|rfl
    · rw [actual];exact r0
    · rw [actual];exact r1.trans h1
    · rw [actual];exact r2
  refine ⟨?_,head,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · have eq : (fun z=>out.tape (2,z))=(fun z=>mid.tape (2,z)):=by funext z;rw [sameTape]
    rw [eq]
    exact texHierarchyPhysicalLoadedInputTapeChartMaterial a room bits (c.heads 2)
      (fun z=>c.tape (2,z)) (fun z=>mid.tape (2,z)) cold word ext
  · intro i hi z;rw [sameTape];exact echo i hi z
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInputLoaderReadyGateMaterial c cut returnPaid (.inl 0) early hit
      (fun st=>st=.inl 2) (fun j hj=>rightFirst j hj) t ht) ⟨.inl 2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
