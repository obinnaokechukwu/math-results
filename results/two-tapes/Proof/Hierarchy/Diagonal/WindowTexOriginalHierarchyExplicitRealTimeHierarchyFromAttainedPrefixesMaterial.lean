module
public import WindowTexOriginalHierarchyUnrestrictedTimeHierarchyFromAttainedPrefixesMaterial
public import WindowTexOriginalHierarchyExplicitClockOrderMaterial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Ordinary deterministic time with a real comparison function:
the underlying finite machine and paid first-halt clocks are
unchanged. Only their eventual numerical upper bound is real. -/
def TexHierarchyOrdinaryRealDTMaterial (f : Nat→ℝ) (L : List Bool→Bool):Prop:=
  ∃ D : TexHierarchyOrdinaryDeciderMaterial,∃ C : ℝ,∃ N : Nat,0≤C ∧
    (∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits)) ∧
    (∀ bits,N≤bits.length → ∃ t : Nat,(t:ℝ)≤C*f bits.length ∧ TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits))

/-- Exactly the manuscript's stated larger explicit shifted
real-log scale, not the smaller simulator rate F. -/
noncomputable def texHierarchyExplicitRealClockMaterial (n : Nat):ℝ:=
  (n:ℝ)*originalPaperRealBaseTwoLog ((n:ℝ)+2)/
    Real.sqrt (originalPaperRealBaseTwoLog (originalPaperRealBaseTwoLog ((n:ℝ)+4)))

/-- The actual finite integer-constructible clock nλ_n is bounded
above by four times the manuscript's displayed real scale beyond
the true dyadic threshold. Hence an ordinary DT(nλ_n) witness is
already an ordinary real-time witness at that exact scale. -/
theorem texHierarchyExplicitIntegerToRealOrdinaryDTMaterial (L : List Bool→Bool)
    (member : TexHierarchyOrdinaryDTMaterial texHierarchyPhysicalConstructibleClockMaterial L):
    TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L:=by
  obtain ⟨D,C,N,total,bound⟩:=member
  obtain ⟨N',large⟩:=texHierarchyIntegerClockSecondBitsEventuallyMaterial 4
  refine ⟨D,4*(C:ℝ),max N N',mul_nonneg (by norm_num) (Nat.cast_nonneg _),total,?_⟩
  intro bits long
  obtain ⟨t,paid,first⟩:=bound bits (Nat.le_trans (Nat.le_max_left _ _) long)
  obtain ⟨positive,wide⟩:=large bits.length (Nat.le_trans (Nat.le_max_right _ _) long)
  have ord : (texHierarchyPhysicalConstructibleClockMaterial bits.length:ℝ)≤4*texHierarchyExplicitRealClockMaterial bits.length:=
    (texHierarchyExplicitClockOrderMaterial bits.length positive wide).1
  refine ⟨t,?_,first⟩
  calc
    _≤(C:ℝ)*(texHierarchyPhysicalConstructibleClockMaterial bits.length:ℝ):=by exact_mod_cast paid
    _≤(C:ℝ)*(4*texHierarchyExplicitRealClockMaterial bits.length):=mul_le_mul_of_nonneg_left ord (Nat.cast_nonneg _)
    _=4*(C:ℝ)*texHierarchyExplicitRealClockMaterial bits.length:=by ring

/-- The exact displayed Section 8 linear-time strict inclusion
with the larger real-log rate. The language is the actual fixed
D26 decider; only the same actual main physical prefix-family
premise remains. -/
theorem texHierarchyExplicitRealTimeHierarchyFromAttainedPrefixesMaterial
    (physical : ∀ D : TexHierarchyOrdinaryDeciderMaterial,∃ K startupConstant : Nat,
      TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant):
    (∀ L,TexHierarchyOrdinaryDTMaterial (fun n=>n) L→
      TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial L) ∧
    TexHierarchyOrdinaryRealDTMaterial texHierarchyExplicitRealClockMaterial texHierarchyPhysicalDiagonalLanguageMaterial ∧
    ¬TexHierarchyOrdinaryDTMaterial (fun n=>n) texHierarchyPhysicalDiagonalLanguageMaterial:=by
  obtain ⟨included,inClock,notLinear⟩:=texHierarchyExplicitClockHierarchyFromAttainedPrefixesMaterial physical
  exact ⟨fun L h=>texHierarchyExplicitIntegerToRealOrdinaryDTMaterial L (included L h),
    texHierarchyExplicitIntegerToRealOrdinaryDTMaterial _ inClock,notLinear⟩

end TwoTapes.Physical.Preparation
