module
public import WindowTexOriginalHierarchyOrdinaryFieldLiftMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Independent integer translation of each ordinary tape
and its physical head; the row sees precisely the same
scanned letters. -/
def texHierarchyOrdinaryTranslateConfigurationMaterial {p : Nat} {Q Γ : Type}
    (shift : Fin p→Int) (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ):
    TexHierarchyOrdinaryConfigurationMaterial p Q Γ:=
  ⟨c.state,fun i=>c.heads i+shift i,fun z=>c.tape (z.1,z.2-shift z.1)⟩

theorem texHierarchyOrdinaryTranslateStepMaterial {p : Nat} {Q Γ : Type}
    (shift : Fin p→Int) (T : TexHierarchyOrdinaryTableMaterial p Q Γ)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ):
    texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryTranslateConfigurationMaterial shift c)=
      texHierarchyOrdinaryTranslateConfigurationMaterial shift (texHierarchyOrdinaryStepMaterial T c):=by
  let row:=T c.state (texHierarchyOrdinaryScanMaterial c)
  have scan : texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryTranslateConfigurationMaterial shift c)=
      texHierarchyOrdinaryScanMaterial c:=by
    funext i
    change c.tape (i,c.heads i+shift i-shift i)=c.tape (i,c.heads i)
    have address : c.heads i+shift i-shift i=c.heads i:=by omega
    rw [address]
  have translatedRow : T (texHierarchyOrdinaryTranslateConfigurationMaterial shift c).state
      (texHierarchyOrdinaryScanMaterial (texHierarchyOrdinaryTranslateConfigurationMaterial shift c))=row:=by
    rw [scan]
    rfl
  have rawRow : T c.state (texHierarchyOrdinaryScanMaterial c)=row:=rfl
  unfold texHierarchyOrdinaryStepMaterial
  rw [translatedRow,rawRow]
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    change c.heads i+shift i+(row.move i).offset=c.heads i+(row.move i).offset+shift i
    omega
  · funext z
    rcases z with ⟨i,z⟩
    change (if z=c.heads i+shift i then row.write i else c.tape (i,z-shift i))=
      if z-shift i=c.heads i then row.write i else c.tape (i,z-shift i)
    by_cases here : z=c.heads i+shift i
    · have translated : z-shift i=c.heads i:=by omega
      rw [ite_eq_left here,ite_eq_left translated]
    · have translated : z-shift i≠c.heads i:=by omega
      rw [ite_eq_right here,ite_eq_right translated]

theorem texHierarchyOrdinaryTranslateRunMaterial {p : Nat} {Q Γ : Type}
    (shift : Fin p→Int) (T : TexHierarchyOrdinaryTableMaterial p Q Γ)
    (c : TexHierarchyOrdinaryConfigurationMaterial p Q Γ) (t : Nat):
    texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
      (texHierarchyOrdinaryTranslateConfigurationMaterial shift c)=
    texHierarchyOrdinaryTranslateConfigurationMaterial shift
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t c):=by
  induction t generalizing c with
  | zero=>rfl
  | succ t ih=>
    change texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial T) t
      (texHierarchyOrdinaryStepMaterial T (texHierarchyOrdinaryTranslateConfigurationMaterial shift c))=_
    rw [texHierarchyOrdinaryTranslateStepMaterial shift T c,ih]
    rfl

end TwoTapes.Physical.Preparation
