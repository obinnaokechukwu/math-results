module
public import WindowTexOriginalHierarchyPhysicalOriginAlphabetHierarchyMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetEventualExclusionMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetFiniteMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

theorem texHierarchyPhysicalOriginAlphabetExcludesEventualTwoTapeMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) {q a : Nat}
    (f : Nat → Nat) (atLeastInput : ∀ n,n≤f n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (M : TexHierarchyTwoTapeMachineMaterial q a) (scale K : ℝ) (scaleOne : 1≤scale) (nonneg : 0≤K)
    (N0 : Nat) (purported : ∀ bits : List Bool,N0≤bits.length → ∃ t : Nat,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some
          (texHierarchyPhysicalOriginAlphabetLanguageMaterial g gp C atLeast bits) ∧
      (t:ℝ)≤K*originalPaperRealRoundRate (scale*(f bits.length:ℝ))):
    False:=
  texHierarchyPhysicalAlphabetExcludesEventualTwoTapeMaterial g gp (texHierarchyPhysicalOriginNormalizeConstructorMaterial g gp C atLeast)
    atLeast f atLeastInput little M scale K scaleOne nonneg N0 purported

end TwoTapes.Physical.Preparation
