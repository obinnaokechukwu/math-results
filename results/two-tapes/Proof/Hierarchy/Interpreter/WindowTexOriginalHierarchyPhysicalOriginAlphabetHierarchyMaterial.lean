module
public import WindowTexOriginalHierarchyPhysicalOriginNormalizedMeasuredMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetFiniteMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Conventional arbitrary finite alphabet clock-maker,
with no terminal-head convention, supplies one actual fixed
diagonal language. The physical return-to-origin is part
of its actual setup, not a new witness or assumed chart. -/
def texHierarchyPhysicalOriginAlphabetLanguageMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):List Bool→Bool:=
  texHierarchyPhysicalAlphabetLanguageMaterial g gp (texHierarchyPhysicalOriginNormalizeConstructorMaterial g gp C atLeast)

theorem texHierarchyPhysicalOriginAlphabetLanguageExactMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) (bits : List Bool):
    let ready:=texHierarchyPhysicalOriginNormalizeConstructorMaterial g gp C atLeast
    ∃ paid≤(2*C.constant+20)*g bits.length+1,
      texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
        (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp ready))
          paid (texHierarchyPhysicalAlphabetDiagonalColdMaterial ready.blank p (TexHierarchyPhysicalOriginNormalControlMaterial Q) bits)).state=
        some (texHierarchyPhysicalOriginAlphabetLanguageMaterial g gp C atLeast bits):=by
  intro ready
  refine ⟨texHierarchyPhysicalAlphabetBudgetMaterial g gp ready bits.length,?_,?_⟩
  · exact Nat.le_refl _
  · exact texHierarchyPhysicalAlphabetLanguageExactMaterial g gp ready atLeast bits

theorem texHierarchyPhysicalOriginAlphabetExcludesTwoTapeMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) {q a : Nat}
    (f : Nat → Nat) (atLeastInput : ∀ n,n≤f n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (M : TexHierarchyTwoTapeMachineMaterial q a) (scale K : ℝ) (scaleOne : 1≤scale) (nonneg : 0≤K)
    (purported : ∀ bits : List Bool,∃ t : Nat,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some
          (texHierarchyPhysicalOriginAlphabetLanguageMaterial g gp C atLeast bits) ∧
      (t:ℝ)≤K*originalPaperRealRoundRate (scale*(f bits.length:ℝ))):
    False:=
  texHierarchyPhysicalAlphabetExcludesTwoTapeMaterial g gp (texHierarchyPhysicalOriginNormalizeConstructorMaterial g gp C atLeast)
    atLeast f atLeastInput little M scale K scaleOne nonneg purported

@[instance_reducible] def texHierarchyPhysicalOriginNormalControlFiniteMaterial (Q : Type) [q:TexHierarchyPhysicalFiniteCodeMaterial Q]:
    TexHierarchyPhysicalFiniteCodeMaterial (TexHierarchyPhysicalOriginNormalControlMaterial Q):=
  texHierarchyPhysicalSumCodeMaterial
    (a:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalFinCodeMaterial 2)
      (b:=texHierarchyPhysicalProdCodeMaterial (a:=q) (b:=texHierarchyPhysicalBoolCodeMaterial)))
    (b:=texHierarchyPhysicalSumCodeMaterial (a:=texHierarchyPhysicalBoolCodeMaterial) (b:=texHierarchyPhysicalUnitCodeMaterial))

@[instance_reducible] def texHierarchyPhysicalOriginAlphabetControllerFiniteMaterial (Q : Type) [q:TexHierarchyPhysicalFiniteCodeMaterial Q]:
    TexHierarchyPhysicalFiniteCodeMaterial (Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial
      (TexHierarchyPhysicalOriginNormalControlMaterial Q)):=
  texHierarchyPhysicalAlphabetControllerFiniteMaterial (TexHierarchyPhysicalOriginNormalControlMaterial Q)
    (q:=texHierarchyPhysicalOriginNormalControlFiniteMaterial Q)

@[instance_reducible] def texHierarchyPhysicalOriginAlphabetSymbolsFiniteMaterial (Γ : Type) [a:TexHierarchyPhysicalFiniteCodeMaterial Γ]:
    TexHierarchyPhysicalFiniteCodeMaterial (TexHierarchyPhysicalClockAlphabetMaterial (Γ×Bool)):=
  texHierarchyPhysicalAlphabetSymbolsFiniteMaterial (Γ×Bool)
    (a:=texHierarchyPhysicalProdCodeMaterial (a:=a) (b:=texHierarchyPhysicalBoolCodeMaterial))

end TwoTapes.Physical.Preparation
