module
public import WindowTexOriginalHierarchyPhysicalAlphabetExclusionMaterial
public import WindowTexOriginalHierarchyPhysicalDiagonalFiniteMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

@[instance_reducible] def texHierarchyPhysicalAlphabetControllerFiniteMaterial (Q : Type) [q:TexHierarchyPhysicalFiniteCodeMaterial Q]:
    TexHierarchyPhysicalFiniteCodeMaterial (Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q):=
  let prep : TexHierarchyPhysicalFiniteCodeMaterial TexHierarchyPhysicalAlphabetPrepControlMaterial:=inferInstance
  texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalFinCodeMaterial 2)
    (b:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalSumCodeMaterial (a:=prep) (b:=q))
      (b:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalRigUniversalFiniteCodeMaterial) (b:=texHierarchyPhysicalBoolCodeMaterial)))

@[instance_reducible] def texHierarchyPhysicalAlphabetSymbolsFiniteMaterial (Γ : Type) [a:TexHierarchyPhysicalFiniteCodeMaterial Γ]:
    TexHierarchyPhysicalFiniteCodeMaterial (TexHierarchyPhysicalClockAlphabetMaterial Γ):=
  texHierarchyPhysicalProdCodeMaterial (a:=a) (b:=texHierarchyPhysicalProdCodeMaterial
    (a:=texHierarchyPhysicalBoolCodeMaterial) (b:=texHierarchyPhysicalDiagonalAlphabetFiniteMaterial))

end TwoTapes.Physical.Preparation
