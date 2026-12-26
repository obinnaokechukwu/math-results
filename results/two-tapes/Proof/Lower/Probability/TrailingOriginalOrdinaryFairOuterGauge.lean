module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Rat.Cast.Order
public import FairRationalCutMaskCoverExact

@[expose] public section

/-! The exact dyadic gauge of the actual original prefix algebra.
Outside that algebra the preliminary price is infinite. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open FairPrefixMasks

def originalOrdinaryMaskSet {n : Nat} (m : Mask n) : Set (Nat → Bool) :=
  {x | maskEventPred m x}

noncomputable def originalOrdinaryFairRationalValue (q : Rat) : ℝ≥0∞ :=
  ENNReal.ofReal (q : ℝ)

noncomputable def originalOrdinaryFairGauge (s : Set (Nat → Bool)) : ℝ≥0∞ := by
  classical
  exact if h : ∃ p : (Σ n : Nat, Mask n), s = originalOrdinaryMaskSet p.2
    then originalOrdinaryFairRationalValue (ratWeight (Classical.choose h).2)
    else ⊤

/-- The actual mask price is independent of its finite presentation,
by the verified original common-prefix refinement theorem. -/
theorem original_ordinary_fair_gauge_mask {n : Nat} (m : Mask n) :
    originalOrdinaryFairGauge (originalOrdinaryMaskSet m) =
      originalOrdinaryFairRationalValue (ratWeight m) := by
  classical
  have existsRep : ∃ p : (Σ d : Nat, Mask d),
      originalOrdinaryMaskSet m = originalOrdinaryMaskSet p.2 := ⟨⟨n,m⟩,rfl⟩
  let p := Classical.choose existsRep
  have same : originalOrdinaryMaskSet m = originalOrdinaryMaskSet p.2 :=
    Classical.choose_spec existsRep
  have evalEq : ∀ x, eval p.2 x 0 = eval m x 0 := by
    intro x
    apply Bool.eq_iff_iff.mpr
    change x ∈ originalOrdinaryMaskSet p.2 ↔ x ∈ originalOrdinaryMaskSet m
    rw [same]
  unfold originalOrdinaryFairGauge
  rw [dite_eq_left existsRep]
  exact congrArg originalOrdinaryFairRationalValue (ratWeight_rep p.2 m evalEq)

/-- The empty event has zero actual gauge. -/
theorem original_ordinary_fair_gauge_empty :
    originalOrdinaryFairGauge ∅ = 0 := by
  have empty : originalOrdinaryMaskSet (fill false 0) = ∅ := by
    ext x
    simp [originalOrdinaryMaskSet, maskEventPred, eval_fill]
  have weight0 : ratWeight (fill false 0) = 0 := by
    unfold ratWeight
    rw [count_empty_prefix]
    exact Rat.zero_mkRat _
  rw [← empty, original_ordinary_fair_gauge_mask, weight0]
  simp [originalOrdinaryFairRationalValue]

/-- Each literal mask splits the preliminary gauge at no extra cost.
This is exactly the finite split used by the standard Carathéodory lemma. -/
theorem original_ordinary_fair_gauge_split {n : Nat} (p : Mask n) (s : Set (Nat → Bool)) :
    originalOrdinaryFairGauge (s ∩ originalOrdinaryMaskSet p) +
      originalOrdinaryFairGauge (s \ originalOrdinaryMaskSet p) ≤
      originalOrdinaryFairGauge s := by
  classical
  by_cases finiteRep : ∃ t : (Σ d : Nat, Mask d), s = originalOrdinaryMaskSet t.2
  · obtain ⟨⟨d,m⟩, hs⟩ := finiteRep
    let N := max d n
    let upM : Mask N := liftTo (Nat.le_max_left d n) m
    let upP : Mask N := liftTo (Nat.le_max_right d n) p
    have mu : originalOrdinaryMaskSet upM = originalOrdinaryMaskSet m := by
      ext x
      change eval upM x 0 = true ↔ eval m x 0 = true
      rw [show eval upM x 0 = eval m x 0 from eval_liftTo (Nat.le_max_left d n) m x 0]
    have pu : originalOrdinaryMaskSet upP = originalOrdinaryMaskSet p := by
      ext x
      change eval upP x 0 = true ↔ eval p x 0 = true
      rw [show eval upP x 0 = eval p x 0 from eval_liftTo (Nat.le_max_right d n) p x 0]
    have cs : originalOrdinaryMaskSet upM ∩ originalOrdinaryMaskSet upP =
        originalOrdinaryMaskSet (agree upM upP) := by
      ext x
      change (eval upM x 0 = true ∧ eval upP x 0 = true) ↔ eval (agree upM upP) x 0 = true
      rw [eval_agree, Bool.and_eq_true]
    have ds : originalOrdinaryMaskSet upM \ originalOrdinaryMaskSet upP =
        originalOrdinaryMaskSet (remove upM upP) := by
      ext x
      change (eval upM x 0 = true ∧ ¬ eval upP x 0 = true) ↔ eval (remove upM upP) x 0 = true
      rw [eval_remove]
      cases bit : eval upP x 0 <;> simp_all
    rw [hs, ← mu, ← pu, cs, ds]
    simp only [original_ordinary_fair_gauge_mask]
    let a := ratWeight (agree upM upP)
    let b := ratWeight (remove upM upP)
    have ha : 0 ≤ (a : ℝ) := Rat.cast_nonneg.mpr (ratWeight_nonnegative _)
    have hb : 0 ≤ (b : ℝ) := Rat.cast_nonneg.mpr (ratWeight_nonnegative _)
    change ENNReal.ofReal (a : ℝ) + ENNReal.ofReal (b : ℝ) ≤
      ENNReal.ofReal (ratWeight upM : ℝ)
    rw [← ENNReal.ofReal_add ha hb, ← Rat.cast_add]
    exact le_of_eq (congrArg originalOrdinaryFairRationalValue (ratWeight_cut upM upP))
  · have topGauge : originalOrdinaryFairGauge s = ⊤ := by
      unfold originalOrdinaryFairGauge
      rw [dite_eq_right finiteRep]
    rw [topGauge]
    exact le_top

end TwoTapes.TrailingInput
