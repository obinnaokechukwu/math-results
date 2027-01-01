module

public import DoubleCritical.UniformExposure
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! V2 source-only candidate: the exact without-replacement moment step
of the revised manuscript (10), on the actual uniform permutation type.
This does not use independent draws of positions or binomial conditioning. -/

@[expose] public section
namespace DoubleCritical.V2Coverage

open scoped BigOperators
open Finset
open DoubleCritical.FiniteExposure

noncomputable section
local instance hypergeomMomentPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

def fraction {A : Type*} [Fintype A] (U : Finset A) : ℝ :=
  (U.card : ℝ) / (Fintype.card A : ℝ)

def remaining {A : Type*} (U S : Finset A) (σ : Equiv.Perm A) : Finset A :=
  S.filter (fun x => σ x ∉ U)

def landingIndicator {A : Type*} (U T : Finset A) (σ : Equiv.Perm A) : ℝ :=
  if ∀ x ∈ T, σ x ∈ U then 1 else 0

/-- Uniform landing of distinct prescribed positions, without replacement. -/
theorem landing_indicator_sum_le {A : Type*} [Fintype A] [Nonempty A]
    (U T : Finset A) :
    (∑ σ : Equiv.Perm A, landingIndicator U T σ) ≤
      (Fintype.card (Equiv.Perm A) : ℝ) * (fraction U)^T.card := by
  classical
  let e : Fin T.card ≃ T :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card T = T.card)).symm
  let f : Fin T.card ↪ A := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have hiff (σ : Equiv.Perm A) :
      (∀ x ∈ T, σ x ∈ U) ↔ ∀ i, σ (f i) ∈ U := by
    constructor
    · intro h i
      exact h (e i).val (e i).property
    · intro h x hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
      have he : f i = x := congrArg Subtype.val hi
      rw [← he]
      exact h i
  have heq : (∑ σ : Equiv.Perm A, landingIndicator U T σ) =
      ((permLanding f U).card : ℝ) := by
    simp only [landingIndicator,hiff]
    rw [← Finset.sum_filter]
    simp [permLanding]
  have hn := perm_landing_ratio f U
  have hreal : ((permLanding f U).card : ℝ) * (Fintype.card A : ℝ)^T.card ≤
      (Fintype.card (Equiv.Perm A) : ℝ) * (U.card : ℝ)^T.card := by
    exact_mod_cast hn
  have hpos : (0 : ℝ) < (Fintype.card A : ℝ)^T.card := by positivity
  rw [heq,fraction,div_pow,← mul_div_assoc]
  exact (le_div_iff₀ hpos).mpr hreal

/-- Probability-generating term as a product of nonnegative factors. -/
theorem remaining_pow_product {A : Type*} (U S : Finset A)
    (σ : Equiv.Perm A) (z : ℝ) :
    z^(remaining U S σ).card =
      ∏ x ∈ S, ((1-z) * (if σ x ∈ U then (1:ℝ) else 0) + z) := by
  classical
  calc
    _ = ∏ x ∈ S, (if σ x ∈ U then (1:ℝ) else z) := by
      rw [Finset.prod_ite]
      simp [remaining]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro x hx
      by_cases h : σ x ∈ U <;> simp [h]

/-- Exactly the powerset expansion in the paper, including the empty
selection and the case that a selected subset cannot be fully covered. -/
theorem remaining_pow_expansion {A : Type*} (U S : Finset A)
    (σ : Equiv.Perm A) (z : ℝ) :
    z^(remaining U S σ).card =
      ∑ T ∈ S.powerset, ((1-z)^T.card * z^(S \ T).card) * landingIndicator U T σ := by
  classical
  rw [remaining_pow_product,Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  have hprod :
      (∏ x ∈ T, (1-z) * (if σ x ∈ U then (1:ℝ) else 0)) =
      (1-z)^T.card * landingIndicator U T σ := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.prod_boole,landingIndicator]
  rw [hprod,Finset.prod_const]
  ring

/-- Equation (10), in exact finite cross-multiplied form.
U is the fixed set of a names; σ induces a uniform a-subset of positions;
S is any fixed set of u currently uncovered positions. -/
theorem hypergeom_moment_step {A : Type*} [Fintype A] [Nonempty A]
    (U S : Finset A) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ σ : Equiv.Perm A, z^(remaining U S σ).card) ≤
      (Fintype.card (Equiv.Perm A) : ℝ) *
        (z+(1-z)*fraction U)^S.card := by
  classical
  let w : Finset A → ℝ := fun T => (1-z)^T.card*z^(S \ T).card
  have hnon (T : Finset A) : 0 ≤ w T :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hz1) _) (pow_nonneg hz _)
  simp_rw [remaining_pow_expansion]
  rw [Finset.sum_comm]
  calc
    _ = ∑ T ∈ S.powerset, w T * ∑ σ : Equiv.Perm A, landingIndicator U T σ := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.mul_sum]
    _ ≤ ∑ T ∈ S.powerset, w T *
        ((Fintype.card (Equiv.Perm A) : ℝ) * (fraction U)^T.card) :=
      Finset.sum_le_sum (fun T hT =>
        mul_le_mul_of_nonneg_left (landing_indicator_sum_le U T) (hnon T))
    _ = (Fintype.card (Equiv.Perm A) : ℝ) *
        ∑ T ∈ S.powerset, (((1-z)*fraction U)^T.card * z^(S \ T).card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [mul_pow]
      dsimp [w]
      ring
    _ = (Fintype.card (Equiv.Perm A) : ℝ) *
        ∏ x ∈ S, ((1-z)*fraction U+z) := by
      rw [Finset.prod_add]
      simp only [Finset.prod_const]
    _ = _ := by rw [Finset.prod_const,add_comm]

end

end DoubleCritical.V2Coverage
