module
public import WindowTexOriginalHierarchySelectedOrdinaryPrefixesMeasuredMaterial
public import WindowTexOriginalHierarchyExplicitRealTimeHierarchyFromAttainedPrefixesMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

theorem texHierarchyOrdinaryAttainedPrefixesMeasuredMaterial :
    ∀ D : TexHierarchyOrdinaryDeciderMaterial,∃ K startupConstant : Nat,
      TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant :=by
  intro D
  let startupConstant:=4*(D.p+1+10)+2*8+115
  exact ⟨8,startupConstant,texHierarchySelectedOrdinaryPrefixesMeasuredMaterial D 8 startupConstant (by decide) (Nat.le_refl _)⟩

theorem texHierarchyUnrestrictedTimeHierarchyMeasuredMaterial {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (f g : Nat→Nat) (atLeastInput : ∀ n,n≤f n) (gAtLeast : ∀ n,n≤g n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (gp : 0<p) (clock : TexHierarchyPhysicalEventualConventionalClockMaterial p Q Γ g gp):
    (∀ L,TexHierarchyOrdinaryDTMaterial f L→TexHierarchyOrdinaryDTMaterial g L) ∧
      ∃ L,TexHierarchyOrdinaryDTMaterial g L ∧ ¬TexHierarchyOrdinaryDTMaterial f L :=
  texHierarchyUnrestrictedTimeHierarchyFromAttainedPrefixesMaterial f g atLeastInput gAtLeast little gp clock
    texHierarchyOrdinaryAttainedPrefixesMeasuredMaterial

theorem texHierarchyExplicitClockHierarchyMeasuredMaterial :
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L →
      TexHierarchyOrdinaryDTMaterial texHierarchyPhysicalConstructibleClockMaterial L) ∧
    TexHierarchyOrdinaryDTMaterial texHierarchyPhysicalConstructibleClockMaterial texHierarchyPhysicalDiagonalLanguageMaterial ∧
    ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) texHierarchyPhysicalDiagonalLanguageMaterial :=
  texHierarchyExplicitClockHierarchyFromAttainedPrefixesMaterial texHierarchyOrdinaryAttainedPrefixesMeasuredMaterial

theorem texHierarchyExplicitRealTimeHierarchyMeasuredMaterial :
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L→
      TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L) ∧
    TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial texHierarchyPhysicalDiagonalLanguageMaterial ∧
    ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) texHierarchyPhysicalDiagonalLanguageMaterial :=
  texHierarchyExplicitRealTimeHierarchyFromAttainedPrefixesMaterial texHierarchyOrdinaryAttainedPrefixesMeasuredMaterial

end TwoTapes.Physical.Preparation
