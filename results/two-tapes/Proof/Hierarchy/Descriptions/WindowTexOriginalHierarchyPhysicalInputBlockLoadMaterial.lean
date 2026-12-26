module
public import WindowTexOriginalHierarchyPhysicalInputBlockWriteMaterial
public import WindowTexOriginalHierarchyPhysicalBlockWidthAnyFirstMaterial
public import WindowTexOriginalHierarchyPhysicalInterpreterRepeatedMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Literal decidable equality on the three finite motion tags. -/
instance texHierarchyMotionDecidableEqMaterial : DecidableEq TwoTapes.StagedDecoder.Motion :=
  fun m n=>by
    cases m <;> cases n <;> first | exact isTrue rfl | exact isFalse (by intro h;cases h)

abbrev TexHierarchyPhysicalInputBlockControlMaterial := Fin 5⊕(TwoTapes.StagedDecoder.Motion×Fin 3)

def texHierarchyPhysicalInputBlockGateMaterial (q : Fin 5):Option (TwoTapes.StagedDecoder.Motion×Fin 3) :=
  if q=4 then some (.right,0) else none

def texHierarchyPhysicalInputBlockLoadTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 TexHierarchyPhysicalInputBlockControlMaterial (Option Bool) :=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalInputBlockWriteTableMaterial
    (texHierarchyPhysicalBlockWidthTableMaterial 1 2) texHierarchyPhysicalInputBlockGateMaterial

/-- Real source-symbol load then actual full-width work-head
advance; the unary width is restored by the measured physical
width stroke. The source and width are exact bytewise echoes. -/
theorem texHierarchyPhysicalInputBlockLoadMaterial (a : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 3 (Fin 5) (Option Bool))
    (entry :c.state=0) (b : Bool) (bit : c.tape (0,c.heads 0)=some b)
    (width : TexHierarchyPhysicalUnaryOperandMaterial c 1 (c.heads 1) a) :
    let paid:=4+1+(2*a+2)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (.right,2) ∧ out.heads 0=c.heads 0 ∧ out.heads 1=c.heads 1 ∧
    out.heads 2=c.heads 2+Int.ofNat a ∧
    TexHierarchyPhysicalEncodedSymbolMaterial (fun z=>out.tape (2,z)) (c.heads 2) (if b then 2 else 1) ∧
    (∀ z,z<c.heads 2∨c.heads 2+2<z → out.tape (2,z)=c.tape (2,z)) ∧
    (∀ i,i≠2 → ∀ z,out.tape (i,z)=c.tape (i,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalInputBlockLoadTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl c)).state≠.inr (.right,2)):=by
  intro paid out
  let T:=texHierarchyPhysicalInputBlockWriteTableMaterial
  let U:=texHierarchyPhysicalBlockWidthTableMaterial (1:Fin 3) 2
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) 4 c
  obtain ⟨done,heads,word,ext,echo,first⟩:=texHierarchyPhysicalInputBlockWriteMaterial c entry b bit
  have early : ∀ t<4,texHierarchyPhysicalInputBlockGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c).state=none:=by
    intro t ht
    unfold texHierarchyPhysicalInputBlockGateMaterial
    rw [ite_eq_right (first t ht)]
  have hit : texHierarchyPhysicalInputBlockGateMaterial mid.state=some (.right,0):=by
    rw [show mid.state=4 from done];rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 3 (TwoTapes.StagedDecoder.Motion×Fin 3) (Option Bool):=⟨(.right,0),mid.heads,mid.tape⟩
  have next1 : next.heads 1=c.heads 1:=congrFun heads 1
  have nextWidth : TexHierarchyPhysicalUnaryOperandMaterial next 1 (next.heads 1) a:=by
    rw [next1]
    refine ⟨?_,?_,?_⟩
    · intro i hi;exact (echo 1 (by decide) _).trans (width.1 i hi)
    · exact (echo 1 (by decide) _).trans width.2.1
    · exact (echo 1 (by decide) _).trans width.2.2
  obtain ⟨term,h1,h2,park,tape,rightFirst⟩:=texHierarchyPhysicalBlockWidthMeasuredMaterial (1:Fin 3) 2 (by decide)
    .right a next rfl nextWidth.1 nextWidth.2.1 nextWidth.2.2
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (2*a+2) next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalInputBlockGateMaterial c 4 (2*a+2) (.right,0) early hit
  have finalTape : out.tape=mid.tape:=by rw [actual];exact tape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · rw [actual];exact (park 0 (by decide) (by decide)).trans (congrFun heads 0)
  · rw [actual];exact h1.trans (congrFun heads 1)
  · rw [actual]
    have edge : final.heads 2=next.heads 2+Int.ofNat a*TwoTapes.StagedDecoder.Motion.right.offset:=h2
    change final.heads 2=c.heads 2+Int.ofNat a
    rw [edge]
    change mid.heads 2+Int.ofNat a*1=_
    rw [heads,Int.mul_one]
  · have tapeEq : (fun z=>out.tape (2,z))=(fun z=>mid.tape (2,z)):=by funext z;rw [finalTape]
    rw [tapeEq];exact word
  · intro z hz;rw [finalTape];exact ext z hz
  · intro i hi z;rw [finalTape];exact echo i hi z
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalInputBlockGateMaterial c 4 (2*a+2) (.right,0) early hit
      (fun q=>q=(.right,2)) (fun j hj=>rightFirst j hj) t ht) ⟨(.right,2),impossible,rfl⟩

/-- Repeated physical loader. At a real completed block, one
stationary-write/read-only row advances the original source
head and returns to mode 0. At the genuine source blank it
enters the distinct done mode; no length is stored in control. -/
def texHierarchyPhysicalInputLoaderTableMaterial :
    TexHierarchyOrdinaryTableMaterial 3 (TexHierarchyPhysicalInputBlockControlMaterial⊕Unit) (Option Bool) :=
  fun st xs=>match st with
  | .inr _=>⟨st,xs,fun _=>.stay⟩
  | .inl q=>
    if q=.inl 0 ∧ xs 0=none then ⟨.inr (),xs,fun _=>.stay⟩
    else if q=.inr (.right,2) then ⟨.inl (.inl 0),xs,fun i=>if i=0 then .right else .stay⟩
    else
      let r:=texHierarchyPhysicalInputBlockLoadTableMaterial q xs
      ⟨.inl r.state,r.write,r.move⟩

end TwoTapes.Physical.Preparation
