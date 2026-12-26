module
public import WindowTexOriginalHierarchyPhysicalUnaryCompareFirstMaterial
public import WindowTexOriginalHierarchyPhysicalFieldRewindMeasuredMaterial
public import WindowTexOriginalHierarchyOrdinaryPhysicalPhaseRunMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual comparison verdict chooses which finite rewind
mode remembers it. Only terminal equal/unequal controls open
this route. -/
def texHierarchyPhysicalFieldCompareGateMaterial (st : Fin 5):Option (Bool×Fin 4):=
  if st=2 then some (true,0) else if st=3 then some (false,0) else none

def texHierarchyPhysicalFieldCompareResetTableMaterial :
    TexHierarchyOrdinaryTableMaterial 2 (Fin 5⊕(Bool×Fin 4)) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial texHierarchyPhysicalUnaryCompareTableMaterial
    texHierarchyPhysicalFieldRewindTableMaterial texHierarchyPhysicalFieldCompareGateMaterial

/-- One actual fixed labeled-table field comparison. Every
physical key cell is traversed to its real delimiter; the first
measured gate is crossed once; the description advances to the
next field while the scratch key is returned to its own start.
The Boolean equality result is the actual finite control and
both physical tapes are completely unchanged. -/
theorem texHierarchyPhysicalFieldCompareResetMaterial (n m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 2 (Fin 5) (Option Bool))
    (mode : c.state=0)
    (left : TexHierarchyUnaryCompareChartMaterial c 0 n)
    (right : TexHierarchyUnaryCompareChartMaterial c 1 m)
    (sentinel : c.tape (1,c.heads 1-1)=none):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalFieldCompareResetTableMaterial)
      ((max n m+1)+1+(m+2)) (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    out.state=.inr (decide (n=m),2) ∧ out.heads 0=c.heads 0+Int.ofNat n+1 ∧
    out.heads 1=c.heads 1 ∧ out.tape=c.tape :=by
  intro out
  let T:=texHierarchyPhysicalUnaryCompareTableMaterial
  let U:=texHierarchyPhysicalFieldRewindTableMaterial
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) (max n m+1) c
  obtain ⟨verdict,h0,h1,echo⟩:=texHierarchyPhysicalUnaryCompareMeasuredMaterial n m c (Or.inl mode) left right
  have first : ∀ j<max n m+1,texHierarchyPhysicalFieldCompareGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) j c).state=none:=by
    intro j hj
    have live:=texHierarchyPhysicalUnaryCompareFirstMaterial n m c (Or.inl mode) left right j (by omega)
    rcases live with eq|eq
    · simp [T,texHierarchyPhysicalFieldCompareGateMaterial,eq]
    · simp [T,texHierarchyPhysicalFieldCompareGateMaterial,eq]
  have hit : texHierarchyPhysicalFieldCompareGateMaterial mid.state=some (decide (n=m),0):=by
    change mid.state=(if c.state=0 ∧ n=m then 2 else 3) at verdict
    rw [verdict]
    by_cases equal : n=m <;> simp [texHierarchyPhysicalFieldCompareGateMaterial,mode,equal]
  let next : TexHierarchyOrdinaryConfigurationMaterial 2 (Bool×Fin 4) (Option Bool):=
    ⟨(decide (n=m),0),mid.heads,mid.tape⟩
  have next0 : next.heads 0=c.heads 0+Int.ofNat n:=h0
  have next1 : next.heads 1=c.heads 1+Int.ofNat m:=h1
  have sameTape : next.tape=c.tape:=echo
  have end0 : next.tape (0,next.heads 0)=some false:=by rw [sameTape,next0];exact left.2
  have end1 : next.tape (1,next.heads 1)=some false:=by rw [sameTape,next1];exact right.2
  have reverseMarks : ∀ i<m,next.tape (1,next.heads 1-1-Int.ofNat i)=some true:=by
    intro i hi
    rw [sameTape,next1]
    have index : m-1-i<m:=by omega
    have natEq : m-1-i+1+i=m:=by omega
    have castEq : Int.ofNat (m-1-i)+1+Int.ofNat i=Int.ofNat m:=by
      have eq:=congrArg Int.ofNat natEq
      simpa only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] using eq
    have addr : c.heads 1+Int.ofNat m-1-Int.ofNat i=c.heads 1+Int.ofNat (m-1-i):=by omega
    rw [addr]
    exact right.1 (m-1-i) index
  have reverseSentinel : next.tape (1,next.heads 1-1-Int.ofNat m)=none:=by
    rw [sameTape,next1]
    have addr : c.heads 1+Int.ofNat m-1-Int.ofNat m=c.heads 1-1:=by omega
    rw [addr]
    exact sentinel
  obtain ⟨final,final0,final1,finalTape⟩:=texHierarchyPhysicalFieldRewindMeasuredMaterial m next
    (decide (n=m)) rfl end0 end1 reverseMarks reverseSentinel
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (m+2) next):=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalFieldCompareGateMaterial c
      (max n m+1) (m+2) (decide (n=m),0) first hit
  rw [actual]
  refine ⟨congrArg Sum.inr final,?_,?_,finalTape.trans sameTape⟩
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (m+2) next).heads 0=_
    rw [final0,next0]
  · change (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (m+2) next).heads 1=_
    rw [final1,next1]
    omega

end TwoTapes.Physical.Preparation
