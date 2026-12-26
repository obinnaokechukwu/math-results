module
public import WindowTexOriginalHierarchyPhysicalConstructibleRigChartMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texHierarchyPhysicalConstructibleRigRawMaterial {p : Nat} {Q : Type}
    (output : Fin p) (mid : TexHierarchyOrdinaryConfigurationMaterial (p+14) Q (Option Bool)):
    TexHierarchyOrdinaryConfigurationMaterial 14 (Fin 3) (Option Bool):=
  ⟨0,fun i=>mid.heads (texHierarchyPhysicalConstructibleRigPutMaterial output i.castSucc),
    fun z=>mid.tape (texHierarchyPhysicalConstructibleRigPutMaterial output z.1.castSucc,z.2)⟩

def texHierarchyPhysicalConstructibleRigClockRawMaterial {p : Nat} {Q : Type}
    (output : Fin p) (mid : TexHierarchyOrdinaryConfigurationMaterial (p+14) Q (Option Bool)):
    TexHierarchyOrdinaryConfigurationMaterial 14 TexHierarchyPhysicalRigUniversalControlMaterial (Option Bool):=
  ⟨texHierarchyPhysicalRigColdModeMaterial,(texHierarchyPhysicalConstructibleRigRawMaterial output mid).heads,
    (texHierarchyPhysicalConstructibleRigRawMaterial output mid).tape⟩

theorem texHierarchyPhysicalConstructibleRigProjectionMaterial {p : Nat} {Q : Type}
    (output : Fin p) (mid : TexHierarchyOrdinaryConfigurationMaterial (p+14) Q (Option Bool)):
    texHierarchyPhysicalIndexedProjectMaterial (texHierarchyPhysicalConstructibleRigPutMaterial output)
      (⟨.inl texHierarchyPhysicalRigColdModeMaterial,mid.heads,mid.tape⟩:
        TexHierarchyOrdinaryConfigurationMaterial (p+14) (TexHierarchyPhysicalRigUniversalControlMaterial⊕Bool) (Option Bool))=
    texHierarchySameAlphabetClockedPhysicalLiftMaterial (texHierarchyPhysicalConstructibleRigClockRawMaterial output mid)
      (fun z=>mid.tape (Fin.castAdd 14 output,z)) (mid.heads (Fin.castAdd 14 output)):=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · simp only [texHierarchyPhysicalIndexedProjectMaterial,texHierarchySameAlphabetClockedPhysicalLiftMaterial,
        texHierarchyPhysicalConstructibleRigClockRawMaterial,texHierarchyPhysicalConstructibleRigRawMaterial,Fin.lastCases_castSucc]
  · funext z
    rcases z with ⟨i,z⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · simp only [texHierarchyPhysicalIndexedProjectMaterial,texHierarchySameAlphabetClockedPhysicalLiftMaterial,
        texHierarchyPhysicalConstructibleRigClockRawMaterial,texHierarchyPhysicalConstructibleRigRawMaterial,Fin.lastCases_castSucc]

theorem texHierarchyPhysicalConstructibleRigSourceMaterial {p : Nat} (output : Fin p):
    texHierarchyPhysicalConstructibleRigPutMaterial output (12:Fin 14).castSucc=
      (⟨p,by omega⟩:Fin (p+14)):=rfl

theorem texHierarchyPhysicalConstructibleRigWorkMaterial {p : Nat} (output : Fin p) (i : Fin 14) (hi : i≠12):
    p<(texHierarchyPhysicalConstructibleRigPutMaterial output i.castSucc).val:=by
  have bound:=i.isLt
  by_cases low : i.val<12
  · unfold texHierarchyPhysicalConstructibleRigPutMaterial
    have lowCast : i.castSucc.val<12:=low
    rw [dite_eq_left lowCast]
    change p<p+1+i.val
    omega
  · have neq : i.val≠12:=by intro eq;exact hi (Fin.ext eq)
    have last : i=13:=Fin.ext (by omega)
    subst i
    change p<p+13
    omega

end TwoTapes.Physical.Preparation
