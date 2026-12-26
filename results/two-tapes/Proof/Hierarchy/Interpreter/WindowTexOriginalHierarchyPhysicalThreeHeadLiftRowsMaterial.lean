module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Embed a genuine three-head physical bank in a larger ordinary
multitape controller. It reads only the three designated finite
tape indices; all other physical heads stay and their scanned
symbols are echoed. Tape addresses are never encoded in control. -/
def texHierarchyThreeHeadProjectMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 i2 : Fin p) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial 3 Q Sym:=
  let index:=fun j : Fin 3=>if j=0 then i0 else if j=1 then i1 else i2
  ⟨c.state,fun j=>c.heads (index j),fun z=>c.tape (index z.1,z.2)⟩

def texHierarchyThreeHeadLiftTableMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 i2 : Fin p) (T : TexHierarchyOrdinaryTableMaterial 3 Q Sym):
    TexHierarchyOrdinaryTableMaterial p Q Sym:=
  fun st xs=>
    let row:=T st (fun j=>xs (if j=0 then i0 else if j=1 then i1 else i2))
    ⟨row.state,
      fun i=>if i=i0 then row.write 0 else if i=i1 then row.write 1 else if i=i2 then row.write 2 else xs i,
      fun i=>if i=i0 then row.move 0 else if i=i1 then row.move 1 else if i=i2 then row.move 2 else .stay⟩

/-- Exact scanned-word row projection and exterior custody on
every other physical tape after one actual primitive row. -/
theorem texHierarchyThreeHeadLiftStepMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 i2 : Fin p) (apart01 : i0≠i1) (apart02 : i0≠i2) (apart12 : i1≠i2)
    (T : TexHierarchyOrdinaryTableMaterial 3 Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 T) c
    texHierarchyThreeHeadProjectMaterial i0 i1 i2 out=
      texHierarchyOrdinaryStepMaterial T (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → i≠i2 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro out
  let row:=T c.state (fun j=>c.tape (if j=0 then i0 else if j=1 then i1 else i2,c.heads (if j=0 then i0 else if j=1 then i1 else i2)))
  have fullRow : texHierarchyThreeHeadLiftTableMaterial i0 i1 i2 T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨row.state,
        fun i=>if i=i0 then row.write 0 else if i=i1 then row.write 1 else if i=i2 then row.write 2 else c.tape (i,c.heads i),
        fun i=>if i=i0 then row.move 0 else if i=i1 then row.move 1 else if i=i2 then row.move 2 else .stay⟩:=rfl
  have smallRow : T (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c))=row:=rfl
  have full : out=⟨row.state,
      fun i=>c.heads i+((if i=i0 then row.move 0 else if i=i1 then row.move 1 else if i=i2 then row.move 2 else .stay):Motion).offset,
      fun z=>if z.2=c.heads z.1 then
        if z.1=i0 then row.write 0 else if z.1=i1 then row.write 1 else if z.1=i2 then row.write 2 else c.tape (z.1,c.heads z.1)
        else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [fullRow]
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyThreeHeadProjectMaterial i0 i1 i2 c)=
      ⟨row.state,
        fun j=>c.heads (if j=0 then i0 else if j=1 then i1 else i2)+(row.move j).offset,
        fun z=>if z.2=c.heads (if z.1=0 then i0 else if z.1=1 then i1 else i2) then row.write z.1 else
          c.tape (if z.1=0 then i0 else if z.1=1 then i1 else i2,z.2)⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [smallRow]
    rfl
  have apart10 : i1≠i0:=Ne.symm apart01
  have apart20 : i2≠i0:=Ne.symm apart02
  have apart21 : i2≠i1:=Ne.symm apart12
  refine ⟨?_,?_,?_⟩
  · rw [full,small]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext j
      have either : j=0∨j=1∨j=2:=by omega
      rcases either with rfl|rfl|rfl
      · simp [texHierarchyThreeHeadProjectMaterial]
      · simp [texHierarchyThreeHeadProjectMaterial,apart10]
      · simp [texHierarchyThreeHeadProjectMaterial,apart20,apart21]
    · funext z
      rcases z with ⟨j,z⟩
      have either : j=0∨j=1∨j=2:=by omega
      rcases either with rfl|rfl|rfl
      · simp [texHierarchyThreeHeadProjectMaterial]
      · simp [texHierarchyThreeHeadProjectMaterial,apart10]
      · simp [texHierarchyThreeHeadProjectMaterial,apart20,apart21]
  · intro i left middle right
    rw [full]
    change c.heads i+((if i=i0 then row.move 0 else if i=i1 then row.move 1 else if i=i2 then row.move 2 else .stay):Motion).offset=_
    rw [ite_eq_right left,ite_eq_right middle,ite_eq_right right]
    exact Int.add_zero _
  · intro i left middle right z
    rw [full]
    change (if z=c.heads i then if i=i0 then row.write 0 else if i=i1 then row.write 1 else if i=i2 then row.write 2 else c.tape (i,c.heads i)
      else c.tape (i,z))=_
    rw [ite_eq_right left,ite_eq_right middle,ite_eq_right right]
    by_cases here : z=c.heads i <;> simp [here]

end TwoTapes.Physical.Preparation
