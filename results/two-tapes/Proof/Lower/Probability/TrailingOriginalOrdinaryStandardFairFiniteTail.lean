module

public import TrailingOriginalOrdinaryStandardFairMeasure
public import FairRationalCutPrefixSplit
public import FairRationalCutOuterSubadditivity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

@[expose] public section

/-! One finite strict-cut witness is enough for a lower
standard expected-time bound. No infinite integral identity is used. -/

namespace TwoTapes.TrailingInput

open scoped ENNReal
open MeasureTheory FairPrefixMasks FairRationalCut Set

private noncomputable def originalOrdinaryPrefixFailureScore
    (s : Nat → Set (Nat → Bool)) : Nat → SimpleFunc (Nat → Bool) ℝ≥0∞
  | 0 => 0
  | k+1 => originalOrdinaryPrefixFailureScore s k +
      (SimpleFunc.const (Nat → Bool) (1 : ℝ≥0∞)).restrict (s k)

private theorem original_ordinary_timeout_score_step
    (s : Nat → Set (Nat → Bool)) (hm : ∀ k, MeasurableSet (s k))
    (k : Nat) (x : Nat → Bool) :
    originalOrdinaryPrefixFailureScore s (k+1) x =
      originalOrdinaryPrefixFailureScore s k x + (s k).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  rw [originalOrdinaryPrefixFailureScore, add_apply, SimpleFunc.restrict_apply _ (hm k),
    SimpleFunc.coe_const]
  rfl

private theorem original_ordinary_timeout_score_card
    (s : Nat → Set (Nat → Bool)) (hm : ∀ k, MeasurableSet (s k))
    (K : Nat) (x : Nat → Bool) :
    originalOrdinaryPrefixFailureScore s K x ≤ (K : ℝ≥0∞) := by
  classical
  induction K with
  | zero => simp [originalOrdinaryPrefixFailureScore]
  | succ K ih =>
      rw [original_ordinary_timeout_score_step s hm]
      have unit : (s K).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := by
        by_cases hit : x ∈ s K
        · rw [Set.indicator_of_mem hit]
        · rw [Set.indicator_of_notMem hit]
          exact zero_le_one
      calc
        _ ≤ (K : ℝ≥0∞) + 1 := add_le_add ih unit
        _ = ((K+1 : Nat) : ℝ≥0∞) := (Nat.cast_succ K).symm

private theorem original_ordinary_timeout_score_le
    (s : Nat → Set (Nat → Bool)) (hm : ∀ k, MeasurableSet (s k))
    (D : (Nat → Bool) → ℝ≥0∞)
    (charge : ∀ k x, x ∈ s k → ((k+1 : Nat) : ℝ≥0∞) ≤ D x) (K : Nat) :
    (fun x => originalOrdinaryPrefixFailureScore s K x) ≤ D := by
  classical
  intro x
  induction K with
  | zero => simp [originalOrdinaryPrefixFailureScore]
  | succ K ih =>
      change originalOrdinaryPrefixFailureScore s (K+1) x ≤ D x
      by_cases hit : x ∈ s K
      · exact (original_ordinary_timeout_score_card s hm (K+1) x).trans (charge K x hit)
      · rw [original_ordinary_timeout_score_step s hm, Set.indicator_of_notMem hit, add_zero]
        exact ih

private theorem original_ordinary_valued_add
    (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    originalOrdinaryFairRationalValue (a+b) =
      originalOrdinaryFairRationalValue a + originalOrdinaryFairRationalValue b := by
  unfold originalOrdinaryFairRationalValue
  rw [Rat.cast_add]
  exact ENNReal.ofReal_add (Rat.cast_nonneg.mpr ha) (Rat.cast_nonneg.mpr hb)

private theorem original_ordinary_score_mask_measurable {n : Nat} (m : Mask n) :
    MeasurableSet (originalOrdinaryMaskSet m) := by
  have inGenerated : MeasurableSet[MeasurableSpace.generateFrom originalOrdinaryMaskFamily]
      (originalOrdinaryMaskSet m) :=
    MeasurableSpace.measurableSet_generateFrom (show
      originalOrdinaryMaskSet m ∈ originalOrdinaryMaskFamily from ⟨⟨n,m⟩,rfl⟩)
  exact Eq.mpr (congrArg (fun space : MeasurableSpace (Nat → Bool) =>
    MeasurableSet[space] (originalOrdinaryMaskSet m))
    original_ordinary_product_sigma_generated_by_masks) inGenerated

private theorem original_ordinary_mask_score_integral
    (depth : Nat → Nat) (mask : (k : Nat) → Mask (depth k)) (K : Nat) :
    (originalOrdinaryPrefixFailureScore (fun k => originalOrdinaryMaskSet (mask k)) K).lintegral
        originalOrdinaryStandardFair =
      originalOrdinaryFairRationalValue (ratPrefixCost (fun k => ratWeight (mask k)) K) := by
  induction K with
  | zero => simp [originalOrdinaryPrefixFailureScore, ratPrefixCost, originalOrdinaryFairRationalValue]
  | succ K ih =>
      rw [originalOrdinaryPrefixFailureScore, SimpleFunc.add_lintegral,
        SimpleFunc.restrict_const_lintegral 1 (original_ordinary_score_mask_measurable (mask K)),
        one_mul, ih, original_ordinary_standard_fair_mask, ratPrefixCost_succ]
      exact (original_ordinary_valued_add _ _
        (ratPrefixCost_nonnegative (fun k => ratWeight (mask k))
          (fun k => ratWeight_nonnegative (mask k)) K) (ratWeight_nonnegative (mask K))).symm

private theorem original_ordinary_cutPrefixSum_ofRat (f : Nat → Rat)
    (hf : ∀ i, 0 ≤ f i) (K : Nat) :
    cutPrefixSum (fun i => ofRat (f i) (hf i)) K =
      ofRat (ratPrefixCost f K) (ratPrefixCost_nonnegative f hf K) := by
  induction K with
  | zero => rfl
  | succ K ih =>
      change add (cutPrefixSum (fun i => ofRat (f i) (hf i)) K) (ofRat (f K) (hf K)) =
        ofRat (ratPrefixCost f (K+1)) (ratPrefixCost_nonnegative f hf (K+1))
      rw [ih, add_ofRat]
      apply FairRationalCut.ext
      intro q
      change q < ratPrefixCost f K + f K ↔ q < ratPrefixCost f (K+1)
      rw [ratPrefixCost_succ]

/-- The exact original mask tail lower cut gives a strict
standard integral lower bound from a single finite witness. It is
enough that failure at integer cap k forces charge at least k+1. -/
theorem original_ordinary_standard_finite_mask_tail_lower
    (depth : Nat → Nat) (mask : (k : Nat) → Mask (depth k))
    (P : Nat → (Nat → Bool) → Prop)
    (exactMask : ∀ k x, maskEventPred (mask k) x ↔ P k x)
    (D : (Nat → Bool) → ℝ≥0∞)
    (charge : ∀ k x, P k x → ((k+1 : Nat) : ℝ≥0∞) ≤ D x)
    (q : Rat) (nonneg : 0 ≤ q)
    (paid : (cutSeries (fun k => rationalMaskOuterCost (P k))).lower q) :
    originalOrdinaryFairRationalValue q <
      MeasureTheory.lintegral originalOrdinaryStandardFair D := by
  classical
  let f : Nat → Rat := fun k => ratWeight (mask k)
  have hf (k : Nat) : 0 ≤ f k := ratWeight_nonnegative (mask k)
  have eventEq : (fun k => rationalMaskOuterCost (P k)) =
      fun k => ofRat (f k) (hf k) := by
    funext k
    have same : P k = maskEventPred (mask k) :=
      funext fun x => propext (exactMask k x).symm
    rw [same, rationalMaskOuterCost_mask]
    change ofRat (ratWeight (mask k)) (ratWeight_nonnegative (mask k)) =
      ofRat (ratWeight (mask k)) (hf k)
    rfl
  rw [eventEq] at paid
  change q < 0 ∨ ∃ K, (cutPrefixSum (fun k => ofRat (f k) (hf k)) K).lower q at paid
  obtain bad | ⟨K, witness⟩ := paid
  · exact (not_lt_of_ge nonneg bad).elim
  · rw [original_ordinary_cutPrefixSum_ofRat f hf] at witness
    change q < ratPrefixCost f K at witness
    have realStrict : (q : ℝ) < (ratPrefixCost f K : ℝ) := Rat.cast_lt.mpr witness
    have strict : originalOrdinaryFairRationalValue q <
        originalOrdinaryFairRationalValue (ratPrefixCost f K) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Rat.cast_nonneg.mpr nonneg)).mpr realStrict
    let s : Nat → Set (Nat → Bool) := fun k => originalOrdinaryMaskSet (mask k)
    have hm (k : Nat) : MeasurableSet (s k) := original_ordinary_score_mask_measurable (mask k)
    have below : (fun x => originalOrdinaryPrefixFailureScore s K x) ≤ D :=
      original_ordinary_timeout_score_le s hm D
        (fun k x hit => charge k x ((exactMask k x).1 hit)) K
    calc
      _ < originalOrdinaryFairRationalValue (ratPrefixCost f K) := strict
      _ = (originalOrdinaryPrefixFailureScore s K).lintegral originalOrdinaryStandardFair :=
        (original_ordinary_mask_score_integral depth mask K).symm
      _ = MeasureTheory.lintegral originalOrdinaryStandardFair
          (fun x => originalOrdinaryPrefixFailureScore s K x) :=
        (SimpleFunc.lintegral_eq_lintegral _ _).symm
      _ ≤ _ := MeasureTheory.lintegral_mono below

end TwoTapes.TrailingInput
