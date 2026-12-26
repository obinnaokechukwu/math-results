module
public import WindowTexOriginalHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial
public import WindowTexOriginalHierarchyPhysicalConventionalClockHierarchyMaterial
public import WindowTexOriginalHierarchyPhysicalEventualConventionalClockMaterial
public import WindowTexOriginalHierarchyPhysicalDiagonalEventualExclusionMaterial
public import WindowTexOriginalHierarchyPhysicalDiagonalOrdinaryMembershipMaterial
public import WindowTexOriginalHierarchyExplicitClockLittleOMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Section 8's general strict unrestricted-tape hierarchy,
conditional on the exact attained selected physical prefix family
for ordinary source deciders. The clock may have arbitrary finite
state/alphabet and arbitrary final head location; its eventual
constructibility bound is uniformized using actual finite
initial computations. The remaining premise is precisely the
main physical upper theorem, not a representative or an
interpreter oracle. -/
theorem texHierarchyUnrestrictedTimeHierarchyFromAttainedPrefixesMaterial {p : Nat} {Q Γ : Type}
    [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (f g : Nat→Nat) (atLeastInput : ∀ n,n≤f n) (gAtLeast : ∀ n,n≤g n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (gp : 0<p) (clock : TexHierarchyPhysicalEventualConventionalClockMaterial p Q Γ g gp)
    (physical : ∀ D : TexHierarchyOrdinaryDeciderMaterial,∃ K startupConstant : Nat,
      TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant):
    (∀ L,TexHierarchyOrdinaryDTMaterial f L→TexHierarchyOrdinaryDTMaterial g L) ∧
      ∃ L,TexHierarchyOrdinaryDTMaterial g L ∧ ¬TexHierarchyOrdinaryDTMaterial f L:=by
  let uniform:=texHierarchyPhysicalEventualConventionalUniformMaterial g gp clock gAtLeast
  let L:=texHierarchyPhysicalConventionalClockLanguageMaterial g gp uniform gAtLeast
  refine ⟨texHierarchyOrdinaryDTInclusionMaterial f g atLeastInput little,
    L,texHierarchyPhysicalConventionalClockDTMembershipMaterial g gp uniform gAtLeast,?_⟩
  intro supposed
  obtain ⟨D,bound,N,total,timeBound⟩:=supposed
  obtain ⟨K,startupConstant,prefixes⟩:=physical D
  obtain ⟨q,a,M,scale,C,N0,scaleOne,nonneg,representative⟩:=
    texHierarchyOrdinaryTwoTapeRepresentativeFromAttainedPrefixesMaterial D L f bound N K startupConstant
      total timeBound prefixes
  exact texHierarchyPhysicalConventionalClockExcludesEventualTwoTapeMaterial g gp uniform gAtLeast f atLeastInput little
    M scale C scaleOne nonneg N0 representative

/-- The concrete actual fixed D26 language gives the explicit
linear-time separation at the exact integer manuscript clock
nλ_n (whose real-log order is verified independently). Only the
same actual main physical prefix premise remains. -/
theorem texHierarchyExplicitClockHierarchyFromAttainedPrefixesMaterial
    (physical : ∀ D : TexHierarchyOrdinaryDeciderMaterial,∃ K startupConstant : Nat,
      TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant):
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L →
      TexHierarchyOrdinaryDTMaterial texHierarchyPhysicalConstructibleClockMaterial L) ∧
    TexHierarchyOrdinaryDTMaterial texHierarchyPhysicalConstructibleClockMaterial texHierarchyPhysicalDiagonalLanguageMaterial ∧
    ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) texHierarchyPhysicalDiagonalLanguageMaterial:=by
  refine ⟨texHierarchyOrdinaryDTInclusionMaterial (fun n=>n) texHierarchyPhysicalConstructibleClockMaterial
      (fun n=>Nat.le_refl n) texHierarchyExplicitClockLittleOMaterial,
    texHierarchyPhysicalDiagonalOrdinaryDTMembershipMaterial,?_⟩
  intro supposed
  obtain ⟨D,bound,N,total,timeBound⟩:=supposed
  obtain ⟨K,startupConstant,prefixes⟩:=physical D
  obtain ⟨q,a,M,scale,C,N0,scaleOne,nonneg,representative⟩:=
    texHierarchyOrdinaryTwoTapeRepresentativeFromAttainedPrefixesMaterial D texHierarchyPhysicalDiagonalLanguageMaterial
      (fun n=>n) bound N K startupConstant total timeBound prefixes
  exact texHierarchyPhysicalDiagonalExcludesEventualTwoTapeMaterial (fun n=>n) (fun n=>Nat.le_refl n)
    texHierarchyExplicitClockLittleOMaterial M scale C scaleOne nonneg N0 representative

end TwoTapes.Physical.Preparation
