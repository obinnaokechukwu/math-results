module
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A fixed finite tape-index chart. Only finite scanned
symbol tuples and finite controller states enter a row;
other physical tapes are true read-only echoes. This
allows the already paid clock tape to be shared with the
interpreter while all input/description and clock setup
scratch stay distinct. -/
def texHierarchyPhysicalIndexedProjectMaterial {p r : Nat} {Q Sym : Type}
    (put : Fin p → Fin r) (c : TexHierarchyOrdinaryConfigurationMaterial r Q Sym) :
    TexHierarchyOrdinaryConfigurationMaterial p Q Sym :=
  ⟨c.state,fun i=>c.heads (put i),fun z=>c.tape (put z.1,z.2)⟩

def texHierarchyPhysicalIndexedLiftTableMaterial {p r : Nat} {Q Sym : Type}
    (put : Fin p → Fin r) (get : Fin r → Option (Fin p)) (T : TexHierarchyOrdinaryTableMaterial p Q Sym) :
    TexHierarchyOrdinaryTableMaterial r Q Sym :=
  fun st xs=>
    let row:=T st (fun i=>xs (put i))
    ⟨row.state,fun i=>match get i with | none=>xs i | some j=>row.write j,
      fun i=>match get i with | none=>.stay | some j=>row.move j⟩

theorem texHierarchyPhysicalIndexedLiftStepMaterial {p r : Nat} {Q Sym : Type}
    (put : Fin p → Fin r) (get : Fin r → Option (Fin p)) (chart : ∀ i,get (put i)=some i)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym) (c : TexHierarchyOrdinaryConfigurationMaterial r Q Sym):
    let out:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalIndexedLiftTableMaterial put get T) c
    texHierarchyPhysicalIndexedProjectMaterial put out=
      texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalIndexedProjectMaterial put c) ∧
    (∀ i,get i=none → out.heads i=c.heads i) ∧
    (∀ i,get i=none → ∀ z,out.tape (i,z)=c.tape (i,z)):=by
  intro out
  let row:=T c.state (fun i=>c.tape (put i,c.heads (put i)))
  have full : out=⟨row.state,
      fun i=>c.heads i+((match get i with | none=>.stay | some j=>row.move j):TwoTapes.StagedDecoder.Motion).offset,
      fun z=>if z.2=c.heads z.1 then match get z.1 with | none=>c.tape (z.1,c.heads z.1) | some j=>row.write j
        else c.tape z⟩:=rfl
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalIndexedProjectMaterial put c)=
      ⟨row.state,fun i=>c.heads (put i)+(row.move i).offset,
        fun z=>if z.2=c.heads (put z.1) then row.write z.1 else c.tape (put z.1,z.2)⟩:=rfl
  refine ⟨?_,?_,?_⟩
  · rw [full,small]
    apply texHierarchyOrdinaryConfigurationExtMaterial
    · rfl
    · funext i
      change c.heads (put i)+((match get (put i) with | none=>.stay | some j=>row.move j):TwoTapes.StagedDecoder.Motion).offset=_
      rw [chart i]
    · funext z
      rcases z with ⟨i,z⟩
      change (if z=c.heads (put i) then match get (put i) with | none=>c.tape (put i,c.heads (put i)) | some j=>row.write j
        else c.tape (put i,z))=_
      rw [chart i]
  · intro i outside
    rw [full]
    change c.heads i+((match get i with | none=>.stay | some j=>row.move j):TwoTapes.StagedDecoder.Motion).offset=_
    rw [outside]
    exact Int.add_zero _
  · intro i outside z
    rw [full]
    change (if z=c.heads i then match get i with | none=>c.tape (i,c.heads i) | some j=>row.write j else c.tape (i,z))=_
    rw [outside]
    by_cases here : z=c.heads i <;> simp [here]

theorem texHierarchyPhysicalIndexedLiftRunMaterial {p r : Nat} {Q Sym : Type}
    (put : Fin p → Fin r) (get : Fin r → Option (Fin p)) (chart : ∀ i,get (put i)=some i)
    (T : TexHierarchyOrdinaryTableMaterial p Q Sym)
    (c : TexHierarchyOrdinaryConfigurationMaterial r Q Sym) (t : Nat):
    let out:=texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalIndexedLiftTableMaterial put get T)) t c
    texHierarchyPhysicalIndexedProjectMaterial put out=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t (texHierarchyPhysicalIndexedProjectMaterial put c) ∧
    (∀ i,get i=none → out.heads i=c.heads i) ∧
    (∀ i,get i=none → ∀ z,out.tape (i,z)=c.tape (i,z)):=by
  induction t generalizing c with
  | zero=>exact ⟨rfl,fun _ _=>rfl,fun _ _ _=>rfl⟩
  | succ t ih=>
    intro out
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalIndexedLiftTableMaterial put get T) c
    obtain ⟨step,head,tape⟩:=texHierarchyPhysicalIndexedLiftStepMaterial put get chart T c
    obtain ⟨later,laterHead,laterTape⟩:=ih next
    refine ⟨?_,?_,?_⟩
    · change texHierarchyPhysicalIndexedProjectMaterial put (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalIndexedLiftTableMaterial put get T)) t next)=
        texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
          (texHierarchyOrdinaryStepMaterial T (texHierarchyPhysicalIndexedProjectMaterial put c))
      rw [later,step]
    · intro i outside;exact (laterHead i outside).trans (head i outside)
    · intro i outside z;exact (laterTape i outside z).trans (tape i outside z)

end TwoTapes.Physical.Preparation
