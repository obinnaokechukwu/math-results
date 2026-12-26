module
public import WindowTexOriginalHierarchyPhysicalDescriptionPrefixCopyMaterial
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial
public import WindowTexOriginalHierarchyPhysicalDescriptionHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

abbrev TexHierarchyPhysicalDescriptionPrefixControlMaterial := (Fin 3⊕Fin 4)⊕Fin 4

def texHierarchyPhysicalDescriptionInputHomeGateMaterial (q : TexHierarchyPhysicalDescriptionPrefixControlMaterial):Option (Fin 3):=
  match q with
  | .inr j=>if j=2 then some 0 else none
  | _=>none

def texHierarchyPhysicalOriginalDescriptionAndInputHomeTableMaterial :
    TexHierarchyOrdinaryTableMaterial 4 (TexHierarchyPhysicalDescriptionPrefixControlMaterial⊕Fin 3) (Option Bool):=
  texHierarchyOrdinaryPhaseTableMaterial
    (texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) texHierarchyPhysicalDescriptionPrefixCopyTableMaterial)
    (texHierarchyPhysicalDescriptionHomeTableMaterial (0:Fin 4)) texHierarchyPhysicalDescriptionInputHomeGateMaterial

/-- The actual description prefix is copied, then the original
input head really returns to the first cell of ALL of x.
The copied e is at its own home; the original input is untouched,
not replaced by its suffix. Tape 3 remains entirely untouched. -/
theorem texHierarchyPhysicalOriginalDescriptionAndInputHomeMaterial (m : Nat)
    (c : TexHierarchyOrdinaryConfigurationMaterial 4 (Fin 3) (Option Bool)) (entry : c.state=0)
    (prefixMarks : ∀ i<m,c.tape (0,c.heads 0+Int.ofNat i)=some true)
    (prefixEnd : c.tape (0,c.heads 0+Int.ofNat m)=some false)
    (bits : ∀ i<m,∃ b,c.tape (0,c.heads 0+Int.ofNat (m+1)+Int.ofNat i)=some b)
    (homeCounter : c.tape (1,c.heads 1-1)=none) (homeInput : c.tape (0,c.heads 0-1)=none):
    let copyPaid:=m+1+1+(m+2)+1+(2*m+2)
    let span:=2*m+1
    let paid:=copyPaid+1+(span+2)
    let seed : TexHierarchyOrdinaryConfigurationMaterial 4 TexHierarchyPhysicalDescriptionPrefixControlMaterial (Option Bool):=
      texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl c)
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalOriginalDescriptionAndInputHomeTableMaterial)
      paid (texHierarchyOrdinaryRetagMaterial Sum.inl seed)
    out.state=.inr 2 ∧ out.heads=c.heads ∧
    (∀ z,out.tape (0,z)=c.tape (0,z)) ∧
    (∀ i<m,out.tape (2,c.heads 2+Int.ofNat i)=c.tape (0,c.heads 0+Int.ofNat (m+1)+Int.ofNat i)) ∧
    out.tape (2,c.heads 2+Int.ofNat m)=none ∧ (∀ z,out.tape (3,z)=c.tape (3,z)) ∧
    (∀ t<paid,(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial texHierarchyPhysicalOriginalDescriptionAndInputHomeTableMaterial)
      t (texHierarchyOrdinaryRetagMaterial Sum.inl seed)).state≠.inr 2):=by
  intro copyPaid span paid seed out
  let T:=texHierarchyPhysicalPrefixLiftTableMaterial (r:=1) texHierarchyPhysicalDescriptionPrefixCopyTableMaterial
  let U:=texHierarchyPhysicalDescriptionHomeTableMaterial (0:Fin 4)
  let small:=texHierarchyPhysicalPrefixProjectMaterial (p:=3) (r:=1) c
  let smallSeed : TexHierarchyOrdinaryConfigurationMaterial 3 TexHierarchyPhysicalDescriptionPrefixControlMaterial (Option Bool):=
    texHierarchyOrdinaryRetagMaterial Sum.inl (texHierarchyOrdinaryRetagMaterial Sum.inl small)
  let mid:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) copyPaid seed
  obtain ⟨done,h0,h1,h2,source,loaded,endMark,_ext,first⟩:=
    texHierarchyPhysicalDescriptionPrefixCopyMaterial m small entry prefixMarks prefixEnd bits homeCounter
  have seedEq : texHierarchyPhysicalPrefixProjectMaterial (p:=3) (r:=1) seed=smallSeed:=rfl
  obtain ⟨proj,park,echo⟩:=texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalDescriptionPrefixCopyTableMaterial seed copyPaid
  rw [seedEq] at proj
  have early : ∀ t<copyPaid,texHierarchyPhysicalDescriptionInputHomeGateMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state=none:=by
    intro t ht
    have prior:=(texHierarchyPhysicalPrefixLiftRunMaterial (r:=1) texHierarchyPhysicalDescriptionPrefixCopyTableMaterial seed t).1
    rw [seedEq] at prior
    let st:=(texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t seed).state
    have absent : st≠.inr 2:=by
      intro same
      exact first t ht ((congrArg (fun x=>x.state) prior).symm.trans same)
    change texHierarchyPhysicalDescriptionInputHomeGateMaterial st=none
    cases eq : st with
    | inl _=>rfl
    | inr j=>
      have neq : j≠2:=by intro same;exact absent (by rw [eq,same])
      simp [texHierarchyPhysicalDescriptionInputHomeGateMaterial,neq]
  have hit : texHierarchyPhysicalDescriptionInputHomeGateMaterial mid.state=some 0:=by
    rw [show mid.state=.inr 2 from (congrArg (fun x=>x.state) proj).trans done] <;> rfl
  let next : TexHierarchyOrdinaryConfigurationMaterial 4 (Fin 3) (Option Bool):=⟨0,mid.heads,mid.tape⟩
  have sourceHead : next.heads 0=c.heads 0+Int.ofNat span:=(congrArg (fun x=>x.heads 0) proj).trans h0
  have sourceEcho (z : Int) : next.tape (0,z)=c.tape (0,z):=(congrArg (fun x=>x.tape (0,z)) proj).trans (source z)
  have nonblank : ∀ i<span,next.tape (0,c.heads 0+Int.ofNat i)≠none:=by
    intro i hi
    rw [sourceEcho]
    by_cases leading : i<m
    · rw [prefixMarks i leading];decide
    · by_cases atEnd : i=m
      · subst i;rw [prefixEnd];decide
      · let j:=i-(m+1)
        have smallJ : j<m:=by dsimp [j,span];dsimp [span] at hi;omega
        have addr : c.heads 0+Int.ofNat i=c.heads 0+Int.ofNat (m+1)+Int.ofNat j:=by dsimp [j];omega
        obtain ⟨b,bit⟩:=bits j smallJ
        rw [addr,bit];exact Option.some_ne_none _
  have left : next.tape (0,c.heads 0-1)=none:=(sourceEcho _).trans homeInput
  obtain ⟨term,head,parked,held,rightFirst⟩:=texHierarchyPhysicalDescriptionHomeMaterial (0:Fin 4) span (c.heads 0)
    next rfl sourceHead nonblank left
  let final:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial U) (span+2) next
  have actual : out=texHierarchyOrdinaryRetagMaterial Sum.inr final:=
    texHierarchyOrdinaryPhaseMeasuredMaterial T U texHierarchyPhysicalDescriptionInputHomeGateMaterial seed copyPaid (span+2) 0 early hit
  have finalTape : out.tape=mid.tape:=by rw [actual];exact held
  have finalHeads : out.heads=c.heads:=by
    funext j
    have values : ∀ i:Fin 4,i=0∨i=1∨i=2∨i=3:=by decide
    rcases values j with rfl|rfl|rfl|rfl
    · rw [actual];exact head
    · rw [actual];exact (parked 1 (by decide)).trans ((congrArg (fun x=>x.heads 1) proj).trans h1)
    · rw [actual];exact (parked 2 (by decide)).trans ((congrArg (fun x=>x.heads 2) proj).trans h2)
    · rw [actual];exact (parked 3 (by decide)).trans (park 3 (by decide))
  refine ⟨?_,finalHeads,?_,?_,?_,?_,?_⟩
  · rw [actual];exact congrArg Sum.inr term
  · intro z;rw [finalTape];exact sourceEcho z
  · intro i hi;rw [finalTape]
    exact (congrArg (fun x=>x.tape (2,c.heads 2+Int.ofNat i)) proj).trans (loaded i hi)
  · rw [finalTape];exact (congrArg (fun x=>x.tape (2,c.heads 2+Int.ofNat m)) proj).trans endMark
  · intro z;rw [finalTape];exact echo 3 (by decide) z
  · intro t ht impossible
    exact (texHierarchyOrdinaryPhaseFirstMaterial T U texHierarchyPhysicalDescriptionInputHomeGateMaterial seed copyPaid (span+2) 0 early hit
      (fun st=>st=2) (fun j hj=>rightFirst j hj) t ht) ⟨2,impossible,rfl⟩

end TwoTapes.Physical.Preparation
