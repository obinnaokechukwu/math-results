module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- Embed a genuine two-head physical bank in a larger ordinary
multitape controller. It reads only the two designated finite
tape indices; all other physical heads stay and their scanned
symbols are echoed. Tape addresses are never encoded in control. -/
def texHierarchyTwoHeadProjectMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 : Fin p) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial 2 Q Sym:=
  let index:=fun j : Fin 2=>if j=0 then i0 else i1
  ⟨c.state,fun j=>c.heads (index j),fun z=>c.tape (index z.1,z.2)⟩

def texHierarchyTwoHeadLiftTableMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 : Fin p) (T : TexHierarchyOrdinaryTableMaterial 2 Q Sym):
    TexHierarchyOrdinaryTableMaterial p Q Sym:=
  fun st xs=>
    let row:=T st (fun j=>xs (if j=0 then i0 else i1))
    ⟨row.state,
      fun i=>if i=i0 then row.write 0 else if i=i1 then row.write 1 else xs i,
      fun i=>if i=i0 then row.move 0 else if i=i1 then row.move 1 else .stay⟩

/-- Exact scanned-word row projection and exterior custody on
every other physical tape after one actual primitive row. -/
theorem texHierarchyTwoHeadLiftStepMaterial {p : Nat} {Q Sym : Type}
    (i0 i1 : Fin p) (apart : i0≠i1)
    (T : TexHierarchyOrdinaryTableMaterial 2 Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Sym):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyTwoHeadLiftTableMaterial i0 i1 T) c
    texHierarchyTwoHeadProjectMaterial i0 i1 out=
      texHierarchyOrdinaryStepMaterial T (texHierarchyTwoHeadProjectMaterial i0 i1 c) ∧
    (∀ i,i≠i0 → i≠i1 → out.heads i=c.heads i) ∧
    (∀ i,i≠i0 → i≠i1 → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro out
  let row:=T c.state (fun j=>c.tape (if j=0 then i0 else i1,c.heads (if j=0 then i0 else i1)))
  have fullRow : texHierarchyTwoHeadLiftTableMaterial i0 i1 T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨row.state,
        fun i=>if i=i0 then row.write 0 else if i=i1 then row.write 1 else c.tape (i,c.heads i),
        fun i=>if i=i0 then row.move 0 else if i=i1 then row.move 1 else .stay⟩:=rfl
  have smallRow : T (texHierarchyTwoHeadProjectMaterial i0 i1 c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyTwoHeadProjectMaterial i0 i1 c))=row:=rfl
  have full : out=⟨row.state,
      fun i=>c.heads i+((if i=i0 then row.move 0 else if i=i1 then row.move 1 else .stay):Motion).offset,
      fun z=>if z.2=c.heads z.1 then
        if z.1=i0 then row.write 0 else if z.1=i1 then row.write 1 else c.tape (z.1,c.heads z.1)
        else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [fullRow]
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyTwoHeadProjectMaterial i0 i1 c)=
      ⟨row.state,
        fun j=>c.heads (if j=0 then i0 else i1)+(row.move j).offset,
        fun z=>if z.2=c.heads (if z.1=0 then i0 else i1) then row.write z.1 else
          c.tape (if z.1=0 then i0 else i1,z.2)⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [smallRow]
    rfl
  have apartBack : i1≠i0:=Ne.symm apart
  refine ⟨?_,?_,?_⟩
  · rw [full,small]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext j
      have either : j=0∨j=1:=by omega
      rcases either with rfl|rfl
      · simp [texHierarchyTwoHeadProjectMaterial]
      · simp [texHierarchyTwoHeadProjectMaterial,apartBack]
    · funext z
      rcases z with ⟨j,z⟩
      have either : j=0∨j=1:=by omega
      rcases either with rfl|rfl
      · simp [texHierarchyTwoHeadProjectMaterial]
      · simp [texHierarchyTwoHeadProjectMaterial,apartBack]
  · intro i left right
    rw [full]
    change c.heads i+((if i=i0 then row.move 0 else if i=i1 then row.move 1 else .stay):Motion).offset=_
    rw [ite_eq_right left,ite_eq_right right]
    exact Int.add_zero _
  · intro i left right z
    rw [full]
    change (if z=c.heads i then if i=i0 then row.write 0 else if i=i1 then row.write 1 else c.tape (i,c.heads i)
      else c.tape (i,z))=_
    rw [ite_eq_right left,ite_eq_right right]
    by_cases here : z=c.heads i <;> simp [here]

end TwoTapes.Physical.Preparation
