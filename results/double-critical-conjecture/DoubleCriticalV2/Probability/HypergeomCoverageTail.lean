module

public import DoubleCriticalV2.Probability.HypergeomPhases
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! V2 source-only candidate: exact event (11), after the independent
phase and representative moment inequality. This is a count on the true
finite sample space, normalized by its cardinality if desired. -/

@[expose] public section
namespace DoubleCritical.V2Coverage

open scoped BigOperators
open Finset
open DoubleCritical.FiniteExposure

noncomputable section
local instance hypergeomCoverageTailPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem theta_range {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (n : ℕ) : 0 ≤ theta U n ∧ theta U n ≤ 1 := by
  unfold theta
  have hn (i : ℕ) : 0 ≤ 1-fraction (U i) := sub_nonneg.mpr (fraction_range (U i)).2
  constructor
  · exact Finset.prod_nonneg (fun i _ => hn i)
  · calc
      _ ≤ ∏ i ∈ Finset.range n, (1:ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => hn i)
          (fun i _ => sub_le_self _ (fraction_range (U i)).1)
      _ = 1 := by simp

/-- The fixed list bound of §5.5, including Markov's factor 2^t. -/
theorem fixed_coverage_exponential {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (S : Finset A) (n M t : ℕ)
    (hθ : (1:ℝ)/100 ≤ theta U n) :
    ((coverageEvent (n:=n) (M:=M) U S t).card : ℝ) ≤
      (Fintype.card (PhaseHistory A n) : ℝ)^M *
        (2:ℝ)^t * Real.exp (-(S.card:ℝ)*M/200) := by
  classical
  let D : ℝ := Fintype.card (PhaseHistory A n)
  let B := coverageEvent (n:=n) (M:=M) U S t
  have hbase : 1-theta U n/2 ≤ Real.exp (-1/200) := by
    calc
      _ ≤ 1-(1:ℝ)/200 := by linarith
      _ ≤ _ := by simpa only [neg_div] using
        Real.one_sub_le_exp_neg (x:=(1/200:ℝ))
  have hnon : 0 ≤ 1-theta U n/2 := by linarith [(theta_range U n).2]
  have hpow := pow_le_pow_left₀ hnon hbase S.card
  have hmid : (D*(1-theta U n/2)^S.card)^M ≤
      (D*(Real.exp (-1/200))^S.card)^M :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg hnon _))
      (mul_le_mul_of_nonneg_left hpow (by positivity)) M
  have hright : ((Real.exp (-1/200))^S.card)^M =
      Real.exp (-(S.card:ℝ)*M/200) := by
    rw [← pow_mul,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hmid' : (D*(1-theta U n/2)^S.card)^M ≤
      D^M * Real.exp (-(S.card:ℝ)*M/200) := by
    calc
      _ ≤ _ := hmid
      _ = D^M * ((Real.exp (-1/200))^S.card)^M := mul_pow _ _ _
      _ = _ := by rw [hright]
  have hmgf := fixed_coverage_event_moment U S n M t
  have hcancel : (2:ℝ)^t*(1/2)^t = 1 := by
    rw [← mul_pow]
    norm_num
  apply le_of_mul_le_mul_right (a:=(1/2:ℝ)^t) ?_ (by positivity)
  calc
    _ ≤ _ := hmgf
    _ ≤ D^M * Real.exp (-(S.card:ℝ)*M/200) := by
      exact hmid'
    _ = _ := by
      change D^M * Real.exp (-(S.card:ℝ)*M/200) =
        (D^M*(2:ℝ)^t*Real.exp (-(S.card:ℝ)*M/200))*(1/2)^t
      rw [show (D^M*(2:ℝ)^t*Real.exp (-(S.card:ℝ)*M/200))*(1/2)^t =
        (D^M*Real.exp (-(S.card:ℝ)*M/200))*((2:ℝ)^t*(1/2)^t) by ring,
        hcancel,mul_one]

/-- Event (11) for all selected masks from a finite list family.
The actual v2 phase geometry supplies the list family and the cardinal
bound by padding a selection of at most 10p names with blanks. -/
theorem coverage_list_union_exponential {A I : Type*} [Fintype A] [Nonempty A]
    (L : Finset I) (U : I→ℕ→Finset A) (S : Finset A) (n M p : ℕ)
    (hS : S.card=3*p)
    (hL : L.card ≤ (1+Fintype.card A*n)^(10*p))
    (hcap : ∀ i∈L,∀ j<n, fraction (U i j) ≤ 35/36)
    (htotal : ∀ i∈L,(∑ j∈Finset.range n, fraction (U i j)) ≤ 10/9) :
    (((L.biUnion (fun i => coverageEvent (n:=n) (M:=M) (U i) S (2000*p))).card : ℝ)) ≤
      (Fintype.card (PhaseHistory A n) : ℝ)^M *
        (1+(Fintype.card A : ℝ)*n)^(10*p) *
        (2:ℝ)^(2000*p) * Real.exp (-(3*(p:ℝ))*M/200) := by
  classical
  let C : ℝ := (Fintype.card (PhaseHistory A n) : ℝ)^M *
      (2:ℝ)^(2000*p) * Real.exp (-(3*(p:ℝ))*M/200)
  let E : I→Finset (Fin M→PhaseHistory A n) :=
    fun i => coverageEvent (n:=n) (M:=M) (U i) S (2000*p)
  have hb : ∀ i∈L, ((E i).card:ℝ) ≤ C := by
    intro i hi
    have h := fixed_coverage_exponential (U i) S n M (2000*p)
      (coverage_theta_bound (U i) n (hcap i hi) (htotal i hi))
    rw [hS,Nat.cast_mul] at h
    exact h
  have hcard : ((L.biUnion E).card : ℝ) ≤ ∑ i∈L, ((E i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s:=L) (t:=E))
  calc
    _ ≤ _ := hcard
    _ ≤ ∑ i∈L,C := Finset.sum_le_sum hb
    _ = (L.card:ℝ)*C := by simp
    _ ≤ (1+(Fintype.card A:ℝ)*n)^(10*p)*C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
    _ = _ := by dsimp [C]; ring

end

end DoubleCritical.V2Coverage
