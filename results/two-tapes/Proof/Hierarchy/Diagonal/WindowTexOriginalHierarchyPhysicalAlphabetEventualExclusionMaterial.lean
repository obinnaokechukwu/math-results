module
public import WindowTexOriginalHierarchyPhysicalAlphabetExclusionMaterial
public import WindowTexOriginalHierarchyPhysicalAlphabetLanguageMaterial
public import WindowTexOriginalHierarchyLittleOClockMarginMaterial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Actual physical diagonal exclusion, using the exact
implemented fixed ready-unary-constructible clock language. This assumes only an
ordinary two-tape purported decider and its true first
halt/real-rate time bound. It no longer assumes an
interpreted execution, loaded frame, clock trace, or
constructed diagonal-language machine. -/
theorem texHierarchyPhysicalAlphabetExcludesEventualTwoTapeMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    (g : Nat → Nat) (gp : 0<p) (clock : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (clockAtLeast : ∀ n,n≤g n) {q a : Nat}
    (f : Nat → Nat) (atLeastInput : ∀ n,n≤f n)
    (little : TexHierarchyRateLittleOMaterial f g)
    (M : TexHierarchyTwoTapeMachineMaterial q a) (scale C : ℝ) (scaleOne : 1≤scale) (nonneg : 0≤C)
    (N0 : Nat) (purported : ∀ bits : List Bool,N0≤bits.length → ∃ t : Nat,
      (∀ i<t,M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) i
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=none) ∧
      M.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial M.table) t
        (texHierarchyOriginalColdOrdinaryConfigurationMaterial M bits)).state=some (texHierarchyPhysicalAlphabetLanguageMaterial g gp clock bits) ∧
      (t:ℝ)≤C*originalPaperRealRoundRate (scale*(f bits.length:ℝ))):
    False:=by
  obtain ⟨A,B,tariff⟩:=texHierarchyPhysicalCanonicalFixedTariffMaterial M
  obtain ⟨N,margin⟩:=texHierarchyEventuallyPrimitiveClockMarginMaterial f g
    atLeastInput clockAtLeast little scale (A:ℝ) ((B:ℝ)*C) scaleOne (by positivity) (mul_nonneg (by positivity) nonneg)
  let e:=texHierarchyCanonicalPhysicalDescriptionMaterial M
  let n:=max (max N N0) (2*e.length+1)
  obtain ⟨bits,suffix,length,prefixEq,_parsed⟩:=texHierarchyDescriptionInputOfLengthMaterial e n (Nat.le_max_right _ _)
  have long : N≤bits.length:=by rw [length];exact (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have large : N0≤bits.length:=by rw [length];exact (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  obtain ⟨t,first,answer,time⟩:=purported bits large
  let T:=texHierarchyCanonicalMachineTableMaterial M
  let payload:=texHierarchyLabeledRowsEncodeMaterial (texHierarchyLabeledTableRowsMaterial T)
  let fields:=texHierarchyLabeledRowsFieldsMaterial (texHierarchyLabeledTableRowsMaterial T)
  let total:=texHierarchyPhysicalRigSetupPaidMaterial (a+3) (a+3+1+payload.length) bits.length fields+
        1+((texHierarchyPhysicalInterpreterCostCapMaterial T+3)*(t+2)+2)
  have actualCap : total≤A*(bits.length+1)+B*t:=tariff bits.length t
  have realCap : (total:ℝ)≤(A:ℝ)*((bits.length:ℝ)+1)+(B:ℝ)*(t:ℝ):=by
    exact_mod_cast actualCap
  have scaleTime : (B:ℝ)*(t:ℝ)≤(B:ℝ)*C*originalPaperRealRoundRate (scale*(f bits.length:ℝ)):=by
    have h:=mul_le_mul_of_nonneg_left time (show 0≤(B:ℝ) from by positivity)
    nlinarith
  have strict : (total:ℝ)<(g bits.length:ℝ):=
    lt_of_le_of_lt (realCap.trans (add_le_add (le_refl ((A:ℝ)*((bits.length:ℝ)+1))) scaleTime)) (margin bits.length long)
  have inside : total<g bits.length:=by exact_mod_cast strict
  have prefixChart : bits=List.replicate (texHierarchyCanonicalPhysicalDescriptionMaterial M).length true++false::
      texHierarchyCanonicalPhysicalDescriptionMaterial M++suffix:=by
    simpa [e,List.append_assoc] using prefixEq
  have contradiction:=texHierarchyPhysicalAlphabetLanguageOppositeMaterial g gp clock clockAtLeast M bits suffix prefixChart t
    (texHierarchyPhysicalAlphabetLanguageMaterial g gp clock bits) first answer inside
  cases outcome : texHierarchyPhysicalAlphabetLanguageMaterial g gp clock bits <;> simp [outcome] at contradiction

end TwoTapes.Physical.Preparation
