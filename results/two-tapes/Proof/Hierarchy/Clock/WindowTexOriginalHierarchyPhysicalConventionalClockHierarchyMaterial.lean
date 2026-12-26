module
public import WindowTexOriginalHierarchyPhysicalConventionalClockMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetOrdinaryMembershipMaterial
public import WindowTexOriginalHierarchyPhysicalOriginAlphabetEventualExclusionMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- One actual ordinary language from the standard
zero-origin finite arbitrary-alphabet constructibility
premise, without a terminal head-location assumption. -/
def texHierarchyPhysicalConventionalClockLanguageMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalConventionalClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):List Bool→Bool:=
  texHierarchyPhysicalOriginAlphabetLanguageMaterial g gp (texHierarchyPhysicalConventionalToOriginMaterial g gp C) atLeast

theorem texHierarchyPhysicalConventionalClockDTMembershipMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalConventionalClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):
    TexHierarchyOrdinaryDTMaterial g (texHierarchyPhysicalConventionalClockLanguageMaterial g gp C atLeast):=
  texHierarchyPhysicalOriginAlphabetOrdinaryDTMembershipMaterial g gp
    (texHierarchyPhysicalConventionalToOriginMaterial g gp C) atLeast

theorem texHierarchyPhysicalConventionalClockExcludesEventualTwoTapeMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalConventionalClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) {q a : Nat}
    (f : Nat → Nat) (atLeastInput : ∀ n,n≤f n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (M : TexHierarchyTwoTapeMachineMaterial q a) (scale K : ℝ) (scaleOne : 1≤scale) (nonneg : 0≤K)
    (N0 : Nat) (purported : ∀ bits : List Bool,N0≤bits.length → ∃ t : Nat,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some
          (texHierarchyPhysicalConventionalClockLanguageMaterial g gp C atLeast bits) ∧
      (t:ℝ)≤K*originalPaperRealRoundRate (scale*(f bits.length:ℝ))):
    False:=
  texHierarchyPhysicalOriginAlphabetExcludesEventualTwoTapeMaterial g gp
    (texHierarchyPhysicalConventionalToOriginMaterial g gp C) atLeast f atLeastInput little M scale K scaleOne nonneg N0 purported

end TwoTapes.Physical.Preparation
