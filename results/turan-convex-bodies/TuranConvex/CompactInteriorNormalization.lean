module

public import TuranConvex.InteriorTest
import all TuranConvex.Interface
import TuranConvex.BodyAutocorrelation
import Mathlib.Tactic.NormNum

/-! # Section 2: original Turán supremum with compact interior support -/

public section

open MeasureTheory
open scoped Pointwise Topology

namespace TuranConvex

/-- The original public supremum is unchanged by imposing topological
support in the open double of the actual symmetric body. -/
theorem turanConstant_interior_double_eq {d : ℕ} (K : SymmetricBody d) :
    let U := (2 : ℝ) • (K.1 : Set (Ambient d))
    turanConstant (interior U) = turanConstant U := by
  let S := (K.1 : Set (Ambient d))
  let U := (2 : ℝ) • S
  change turanConstant (interior U) = turanConstant U
  have hU : IsCompact U := K.1.isCompact.smul (2 : ℝ)
  have hConv : Convex ℝ U := K.1.convex.smul (2 : ℝ)
  have h0S : (0 : Ambient d) ∈ interior S := by
    obtain ⟨x,hx⟩ := K.2.2
    have hn : -x ∈ interior S := by
      apply interior_maximal (t := (fun z : Ambient d ↦ -z) ⁻¹' interior S)
        (s := S) ?_ (isOpen_interior.preimage continuous_neg)
      · simpa using hx
      · intro y hy
        change y ∈ (K.1 : Set (Ambient d))
        simpa using K.2.1 (-y) (interior_subset hy)
    simpa only [midpoint_self_neg] using K.1.convex.interior.midpoint_mem hx hn
  have h0U : (0 : Ambient d) ∈ interior U := by
    rw [show interior U = (2 : ℝ) • interior S from interior_smul₀ (by norm_num) S]
    simpa only [smul_zero] using Set.smul_mem_smul_set (a := (2 : ℝ)) h0S
  have hneU : (ObjectiveValues U).Nonempty := by
    obtain ⟨hA,hObj⟩ := normalized_bodyAutocorrelation_admissible K
    exact ⟨(volume S).toReal, _, hA, hObj.symm⟩
  have hT : 0 < turanConstant U :=
    (bodyAutocorrelation_identities K).1.trans_le (turanConstant_volume_bounds K).1
  have hneI : (ObjectiveValues (interior U)).Nonempty := by
    obtain ⟨f,hf,_,_⟩ := exists_interior_test_of_lt_turanConstant U 0 hU hConv h0U hneU hT
    exact ⟨(∫ x, f x).re,f,hf,rfl⟩
  have hIncl : ObjectiveValues (interior U) ⊆ ObjectiveValues U := by
    rintro _ ⟨f,⟨hC,hPD,hf0,hs⟩,rfl⟩
    exact ⟨f,⟨hC,hPD,hf0,hs.trans interior_subset⟩,rfl⟩
  have hBd := objectiveValues_bddAbove_isCompact hU
  refine le_antisymm (csSup_le_csSup hBd hneI hIncl) ?_
  apply le_of_not_gt
  intro hlt
  obtain ⟨f,hf,_,hv⟩ := exists_interior_test_of_lt_turanConstant U
    (turanConstant (interior U)) hU hConv h0U hneU hlt
  have hmem : (∫ x, f x).re ∈ ObjectiveValues (interior U) := ⟨f,hf,rfl⟩
  exact (not_lt_of_ge (le_csSup (hBd.mono hIncl) hmem)) hv

/-- Equivalently one may explicitly require compact topological support
in the open double; this is the normalization used in the sampling section. -/
theorem turanConstant_compactInterior_double_sup_eq {d : ℕ} (K : SymmetricBody d) :
    let U := (2 : ℝ) • (K.1 : Set (Ambient d))
    sSup {r : ℝ | ∃ f : Ambient d → ℂ,
      Admissible (interior U) f ∧ HasCompactSupport f ∧ r = (∫ x, f x).re} =
      turanConstant U := by
  let U := (2 : ℝ) • (K.1 : Set (Ambient d))
  let V := {r : ℝ | ∃ f : Ambient d → ℂ,
    Admissible (interior U) f ∧ HasCompactSupport f ∧ r = (∫ x, f x).re}
  change sSup V = turanConstant U
  have hU : IsCompact U := K.1.isCompact.smul (2 : ℝ)
  have hV : V = ObjectiveValues (interior U) := by
    ext r
    constructor
    · rintro ⟨f,hf,_,hr⟩
      exact ⟨f,hf,hr⟩
    · rintro ⟨f,hf,hr⟩
      have hc : HasCompactSupport f :=
        hU.of_isClosed_subset (isClosed_tsupport f) (hf.2.2.2.trans interior_subset)
      exact ⟨f,hf,hc,hr⟩
  rw [hV]
  exact turanConstant_interior_double_eq K

end TuranConvex
