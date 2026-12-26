module
public import WindowTexOriginalHierarchyIntegerClockRealRateMaterial
public import WindowTexOriginalHierarchyPhysicalDiagonalExclusionMaterial
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- The actual integer second bit length tends to infinity;
explicit finite dyadic thresholds suffice, independent of a
real-log limit theorem. -/
theorem texHierarchyIntegerClockSecondBitsEventuallyMaterial (K : Nat):
    ∃ N : Nat,∀ n≥N,0<n ∧ K≤texHierarchyClockVMaterial n:=by
  refine ⟨2^(2^K),?_⟩
  intro n hn
  have basePos : 0<(2:Nat)^(2^K):=Nat.pow_pos (by decide)
  have positive : 0<n:=Nat.lt_of_lt_of_le basePos hn
  have first : 2^K≤n.log2:=(Nat.le_log2 (Nat.ne_of_gt positive)).2 hn
  have Jbound : 2^K≤texHierarchyClockJMaterial n:=by unfold texHierarchyClockJMaterial;omega
  have Jpos : 0<texHierarchyClockJMaterial n:=by unfold texHierarchyClockJMaterial;omega
  have second : K≤(texHierarchyClockJMaterial n).log2:=(Nat.le_log2 (Nat.ne_of_gt Jpos)).2 Jbound
  refine ⟨positive,?_⟩
  unfold texHierarchyClockVMaterial
  omega

/-- Exact little-o hypothesis for the explicit manuscript
clock g(n)=nλ_n and identity f(n)=n, using its actual
integer λ selector and the actual shifted real rate F. -/
theorem texHierarchyExplicitClockLittleOMaterial :
    TexHierarchyRateLittleOMaterial (fun n=>n) texHierarchyPhysicalConstructibleClockMaterial:=by
  intro ε ep
  have squarePos : 0<(ε/4)^2:=by positivity
  obtain ⟨K,Kbound⟩:=exists_nat_ge (1/(ε/4)^2:ℝ)
  obtain ⟨N,large⟩:=texHierarchyIntegerClockSecondBitsEventuallyMaterial (max K 4)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨positive,wide⟩:=large n hn
  have Kwide : K≤texHierarchyClockVMaterial n:=(Nat.le_max_left _ _).trans wide
  have four : 4≤texHierarchyClockVMaterial n:=(Nat.le_max_right _ _).trans wide
  have Vbound : (1/(ε/4)^2:ℝ)≤(texHierarchyClockVMaterial n:ℝ):=
    Kbound.trans (Nat.cast_le.mpr Kwide)
  have small : 1≤(ε/4)^2*(texHierarchyClockVMaterial n:ℝ):=by
    have h:=(div_le_iff₀ squarePos).mp Vbound
    nlinarith
  exact texHierarchyIntegerClockRateMarginMaterial ε ep n positive four small

/-- The actual fixed physical 26-tape diagonal language
cannot have a fixed two-tape representative running within
the manuscript rate F(c n) times a constant. With the actual
unrestricted-tape-to-two-tape upper simulation, this yields
the strict linear-time hierarchy consequence. -/
theorem texHierarchyExplicitClockExcludesLinearTwoTapeRateMaterial {q a : Nat}
    (M : TexHierarchyTwoTapeMachineMaterial q a) (scale C : ℝ) (scaleOne : 1≤scale) (nonneg : 0≤C)
    (purported : ∀ bits : List Bool,∃ t : Nat,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some (texHierarchyPhysicalDiagonalLanguageMaterial bits) ∧
      (t:ℝ)≤C*originalPaperRealRoundRate (scale*(bits.length:ℝ))):
    False:=
  texHierarchyPhysicalDiagonalExcludesTwoTapeMaterial (fun n=>n) (fun n=>Nat.le_refl n)
    texHierarchyExplicitClockLittleOMaterial M scale C scaleOne nonneg purported

end TwoTapes.Physical.Preparation
