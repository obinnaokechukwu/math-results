module
public import WindowTexOriginalHierarchyPhysicalPrefixLiftMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.StagedDecoder

/-- A physical per-tape symbol projection and corresponding
write operation. The same physical tape/head carries both
fields: no extra simulated motion or supplied command. -/
def texHierarchyOrdinaryFieldProjectMaterial {p : Nat} {Q X Y : Type}
    (get : Fin p → X → Y) (c : TexHierarchyOrdinaryConfigurationMaterial p Q X):
    TexHierarchyOrdinaryConfigurationMaterial p Q Y:=
  ⟨c.state,c.heads,fun z=>get z.1 (c.tape z)⟩

def texHierarchyOrdinaryFieldLiftTableMaterial {p : Nat} {Q X Y : Type}
    (get : Fin p → X → Y) (put : Fin p → X → Y → X)
    (T : TexHierarchyOrdinaryTableMaterial p Q Y):TexHierarchyOrdinaryTableMaterial p Q X:=
  fun q xs=>
    let row:=T q (fun i=>get i (xs i))
    ⟨row.state,fun i=>put i (xs i) (row.write i),row.move⟩

theorem texHierarchyOrdinaryFieldLiftStepMaterial {p : Nat} {Q X Y : Type}
    (get : Fin p → X → Y) (put : Fin p → X → Y → X)
    (lens : ∀ i x y,get i (put i x y)=y)
    (T : TexHierarchyOrdinaryTableMaterial p Q Y) (c : TexHierarchyOrdinaryConfigurationMaterial p Q X):
    texHierarchyOrdinaryFieldProjectMaterial get
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T) c)=
    texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryFieldProjectMaterial get c):=by
  let row:=T c.state (fun i=>get i (c.tape (i,c.heads i)))
  have rawRow : texHierarchyOrdinaryFieldLiftTableMaterial get put T c.state (texHierarchyOrdinaryScanMaterial c)=
      ⟨row.state,fun i=>put i (c.tape (i,c.heads i)) (row.write i),row.move⟩:=rfl
  have smallRow : T (texHierarchyOrdinaryFieldProjectMaterial get c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryFieldProjectMaterial get c))=row:=rfl
  have raw : texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T) c=
      ⟨row.state,fun i=>c.heads i+(row.move i).offset,
        fun z=>if z.2=c.heads z.1 then put z.1 (c.tape (z.1,c.heads z.1)) (row.write z.1) else c.tape z⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [rawRow]
  have small : texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryFieldProjectMaterial get c)=
      ⟨row.state,fun i=>c.heads i+(row.move i).offset,
        fun z=>if z.2=c.heads z.1 then row.write z.1 else get z.1 (c.tape z)⟩:=by
    unfold texHierarchyOrdinaryStepMaterial
    rw [smallRow]
    rfl
  rw [raw,small]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change get i (if z=c.heads i then put i (c.tape (i,c.heads i)) (row.write i) else c.tape (i,z))=
      if z=c.heads i then row.write i else get i (c.tape (i,z))
    by_cases here : z=c.heads i
    · rw [ite_eq_left here,ite_eq_left here,lens]
    · rw [ite_eq_right here,ite_eq_right here]

theorem texHierarchyOrdinaryFieldLiftRunMaterial {p : Nat} {Q X Y : Type}
    (get : Fin p → X → Y) (put : Fin p → X → Y → X)
    (lens : ∀ i x y,get i (put i x y)=y)
    (T : TexHierarchyOrdinaryTableMaterial p Q Y) (c : TexHierarchyOrdinaryConfigurationMaterial p Q X) (t : Nat):
    texHierarchyOrdinaryFieldProjectMaterial get
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t c)=
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t (texHierarchyOrdinaryFieldProjectMaterial get c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    change texHierarchyOrdinaryFieldProjectMaterial get
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t
        (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T) c))=
      texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
        (texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryFieldProjectMaterial get c))
    rw [ih,texHierarchyOrdinaryFieldLiftStepMaterial get put lens T c]

/-- A separate literal observer is untouched under every paid
row if the write operation preserves it for every scanned
symbol. This is used to retain the original binary input or
independent generator clock track. -/
theorem texHierarchyOrdinaryFieldLiftObserverMaterial {p : Nat} {Q X Y Z : Type}
    (get : Fin p → X → Y) (put : Fin p → X → Y → X)
    (observe : Fin p → X → Z) (held : ∀ i x y,observe i (put i x y)=observe i x)
    (T : TexHierarchyOrdinaryTableMaterial p Q Y) (c : TexHierarchyOrdinaryConfigurationMaterial p Q X) (t : Nat):
    ∀ i z,observe i ((texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t c).tape (i,z))=
      observe i (c.tape (i,z)):=by
  induction t generalizing c with
  | zero=>exact fun _ _=>rfl
  | succ t ih=>
    intro i z
    let next:=texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T) c
    change observe i ((texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyOrdinaryFieldLiftTableMaterial get put T)) t next).tape (i,z))=_
    rw [ih next i z]
    let row:=T c.state (fun j=>get j (c.tape (j,c.heads j)))
    change observe i (if z=c.heads i then put i (c.tape (i,c.heads i)) (row.write i) else c.tape (i,z))=_
    by_cases here : z=c.heads i
    · rw [ite_eq_left here,held,here]
    · rw [ite_eq_right here]

end TwoTapes.Physical.Preparation
