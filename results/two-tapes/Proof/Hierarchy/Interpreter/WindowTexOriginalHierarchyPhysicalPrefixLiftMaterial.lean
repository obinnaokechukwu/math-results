module
public import WindowTexOriginalHierarchyPhysicalClockRowsMaterial
public import WindowTexOriginalHierarchyPrimitiveClockMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A finite p-head bank mounted on the first p physical tapes
of a larger fixed ordinary machine. All r additional tapes are
echoed and their heads parked. No numerical address or command
is passed to the row table. -/
def texHierarchyPhysicalPrefixProjectMaterial {p r : Nat} {Q Sym : Type}
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+r) Q Sym):
    TexHierarchyOrdinaryConfigurationMaterial p Q Sym:=
  ⟨c.state,fun i=>c.heads (Fin.castAdd r i),fun z=>c.tape (Fin.castAdd r z.1,z.2)⟩

def texHierarchyPhysicalPrefixLiftTableMaterial {p r : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym):
    TexHierarchyOrdinaryTableMaterial (p+r) Q Sym:=
  fun st xs=>
    let row:=T st (fun i=>xs (Fin.castAdd r i))
    ⟨row.state,fun i=>if h:i.val<p then row.write (i.castLT h) else xs i,
      fun i=>if h:i.val<p then row.move (i.castLT h) else .stay⟩

theorem texHierarchyPhysicalPrefixLiftStepMaterial {p r : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+r) Q Sym):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=r) T) c
    texHierarchyPhysicalPrefixProjectMaterial out=texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalPrefixProjectMaterial c) ∧
    (∀ i,p≤i.val → out.heads i=c.heads i) ∧ (∀ i,p≤i.val → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  intro out
  let row:=T c.state (fun i=>c.tape (Fin.castAdd r i,c.heads (Fin.castAdd r i)))
  have fullRow : texHierarchyPhysicalPrefixLiftTableMaterial (r:=r) T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨row.state,fun i=>if h:i.val<p then row.write (i.castLT h) else c.tape (i,c.heads i),
       fun i=>if h:i.val<p then row.move (i.castLT h) else .stay⟩:=rfl
  have full : out=⟨row.state,fun i=>c.heads i+((if h:i.val<p then row.move (i.castLT h) else .stay):Motion).offset,
      fun z=>if z.2=c.heads z.1 then if h:z.1.val<p then row.write (z.1.castLT h) else c.tape (z.1,c.heads z.1)
        else c.tape z⟩:=by
    unfold out texHierarchyOrdinaryStepMaterial
    rw [fullRow]
  have smallRow : T (texHierarchyPhysicalPrefixProjectMaterial c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyPhysicalPrefixProjectMaterial c))=row:=rfl
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalPrefixProjectMaterial c)=
      ⟨row.state,fun i=>c.heads (Fin.castAdd r i)+(row.move i).offset,
        fun z=>if z.2=c.heads (Fin.castAdd r z.1) then row.write z.1 else c.tape (Fin.castAdd r z.1,z.2)⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [smallRow]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [full,small]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext i
      change c.heads (Fin.castAdd r i)+((if h:(Fin.castAdd r i).val<p then row.move ((Fin.castAdd r i).castLT h) else .stay):Motion).offset=_
      rw [dite_eq_left (show (Fin.castAdd r i).val<p from i.isLt)] <;> rfl
    · funext z
      rcases z with ⟨i,z⟩
      change (if z=c.heads (Fin.castAdd r i) then if h:(Fin.castAdd r i).val<p then row.write ((Fin.castAdd r i).castLT h)
        else c.tape (Fin.castAdd r i,c.heads (Fin.castAdd r i)) else c.tape (Fin.castAdd r i,z))=_
      rw [dite_eq_left (show (Fin.castAdd r i).val<p from i.isLt)] <;> rfl
  · intro i outside
    rw [full]
    change c.heads i+((if h:i.val<p then row.move (i.castLT h) else .stay):Motion).offset=_
    rw [dite_eq_right (Nat.not_lt_of_ge outside)]
    exact Int.add_zero _
  · intro i outside z
    rw [full]
    change (if z=c.heads i then if h:i.val<p then row.write (i.castLT h) else c.tape (i,c.heads i) else c.tape (i,z))=_
    rw [dite_eq_right (Nat.not_lt_of_ge outside)]
    by_cases here : z=c.heads i <;> simp [here]

theorem texHierarchyPhysicalPrefixLiftRunMaterial {p r : Nat} {Q Sym : Type}
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial (p+r) Q Sym) (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=r) T)) t c
    texHierarchyPhysicalPrefixProjectMaterial out=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t (texHierarchyPhysicalPrefixProjectMaterial c) ∧
    (∀ i,p≤i.val → out.heads i=c.heads i) ∧ (∀ i,p≤i.val → ∀ z,out.tape (i,z)=c.tape (i,z)) :=by
  induction t generalizing c with
  | zero=>exact ⟨rfl,fun _ _=>rfl,fun _ _ _=>rfl⟩
  | succ t ih=>
    intro out
    let c1:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=r) T) c
    obtain ⟨step,head,tape⟩:=texHierarchyPhysicalPrefixLiftStepMaterial T c
    obtain ⟨prior,priorHead,priorTape⟩:=ih c1
    refine ⟨?_,?_,?_⟩
    · change texHierarchyPhysicalPrefixProjectMaterial (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalPrefixLiftTableMaterial (r:=r) T)) t c1)=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
          (texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalPrefixProjectMaterial c))
      rw [prior,step]
    · intro i outside
      exact (priorHead i outside).trans (head i outside)
    · intro i outside z
      exact (priorTape i outside z).trans (tape i outside z)

end TwoTapes.Physical.Preparation
