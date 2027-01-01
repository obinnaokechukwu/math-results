module

public import DoubleCriticalV2.Probability.HypergeomMoment
public import DoubleCritical.SequentialExposure
public import DoubleCritical.CoverageExposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! V2 source-only candidate: iterate the uniform permutation moment over
independent phases, then over independent representative copies. -/

@[expose] public section
namespace DoubleCritical.V2Coverage

open scoped BigOperators
open Finset
open DoubleCritical.FiniteExposure

noncomputable section
local instance hypergeomPhasesPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p

abbrev PhaseHistory (A : Type*) (n : ℕ) :=
  History (fun _ => Equiv.Perm A) n

def afterPhases {A : Type*} (U : ℕ→Finset A) (S : Finset A) :
    (n : ℕ) → PhaseHistory A n → Finset A
  | 0, _ => S
  | n+1, ω => remaining (U n) (afterPhases U S n ω.1) ω.2

def theta {A : Type*} [Fintype A] (U : ℕ→Finset A) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1-fraction (U i))

theorem fraction_range {A : Type*} [Fintype A] [Nonempty A] (U : Finset A) :
    0 ≤ fraction U ∧ fraction U ≤ 1 := by
  unfold fraction
  constructor
  · positivity
  · have h : (U.card : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast U.card_le_univ
    exact (div_le_one (by positivity)).mpr h

/-- Iterate backwards in the generating parameter, using the literal
independent finite product of permutations, not an assumed moment law. -/
theorem phase_moment_bound {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (S : Finset A) (n : ℕ)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ ω : PhaseHistory A n, z^(afterPhases U S n ω).card) ≤
      (Fintype.card (PhaseHistory A n) : ℝ) *
        (1-(1-z)*theta U n)^S.card := by
  classical
  induction n generalizing z with
  | zero =>
    have hc : Fintype.card (PhaseHistory A 0) = 1 :=
      @Fintype.card_unique PUnit inferInstance (historyFintype (fun _ => Equiv.Perm A) 0)
    simp [afterPhases,theta,hc]
  | succ n ih =>
    let z' := z+(1-z)*fraction (U n)
    have hf := fraction_range (U n)
    have hz' : 0 ≤ z' := add_nonneg hz (mul_nonneg (sub_nonneg.mpr hz1) hf.1)
    have hz'1 : z' ≤ 1 := by
      dsimp [z']
      nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hf.2)]
    have hc : Fintype.card (PhaseHistory A (n+1)) =
        Fintype.card (PhaseHistory A n)*Fintype.card (Equiv.Perm A) := by
      change Fintype.card (PhaseHistory A n × Equiv.Perm A)=_
      simp
    change (∑ ω : PhaseHistory A n × Equiv.Perm A,
      z^(remaining (U n) (afterPhases U S n ω.1) ω.2).card) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ ω : PhaseHistory A n, (Fintype.card (Equiv.Perm A) : ℝ) *
          z'^(afterPhases U S n ω).card :=
        Finset.sum_le_sum (fun ω _ => hypergeom_moment_step (U n)
          (afterPhases U S n ω) z hz hz1)
      _ = (Fintype.card (Equiv.Perm A) : ℝ) *
          ∑ ω : PhaseHistory A n, z'^(afterPhases U S n ω).card := by
        rw [Finset.mul_sum]
      _ ≤ (Fintype.card (Equiv.Perm A) : ℝ) *
          ((Fintype.card (PhaseHistory A n) : ℝ) *
            (1-(1-z')*theta U n)^S.card) :=
        mul_le_mul_of_nonneg_left (ih z' hz' hz'1) (by positivity)
      _ = _ := by
        have he : 1-(1-z')*theta U n = 1-(1-z)*theta U (n+1) := by
          unfold theta z'
          rw [Finset.prod_range_succ]
          ring
        rw [he,hc,Nat.cast_mul]
        ring

theorem coverage_theta_bound {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (n : ℕ)
    (hcap : ∀ i<n, fraction (U i) ≤ 35/36)
    (htotal : (∑ i∈Finset.range n, fraction (U i)) ≤ 10/9) :
    (1:ℝ)/100 ≤ theta U n := by
  exact uncovered_theta (Finset.range n) (fun i => fraction (U i))
    (fun i hi => ⟨(fraction_range (U i)).1,hcap i (Finset.mem_range.mp hi)⟩) htotal

/-- All M representatives receive independent phase histories.
This is exactly the product probability space used in §5.5. -/
def totalUncovered {A : Type*} {n M : ℕ} (U : ℕ→Finset A) (S : Finset A)
    (ω : Fin M→PhaseHistory A n) : ℕ :=
  ∑ i, (afterPhases U S n (ω i)).card

theorem representative_moment {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (S : Finset A) (n M : ℕ)
    (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ ω : Fin M→PhaseHistory A n, z^(totalUncovered U S ω)) ≤
      ((Fintype.card (PhaseHistory A n) : ℝ) *
        (1-(1-z)*theta U n)^S.card)^M := by
  classical
  have hpoint (ω : Fin M→PhaseHistory A n) :
      z^(totalUncovered U S ω) = ∏ i, z^(afterPhases U S n (ω i)).card := by
    exact (Finset.prod_pow_eq_pow_sum _ _ z).symm
  simp_rw [hpoint]
  calc
    _ = (∑ η : PhaseHistory A n, z^(afterPhases U S n η).card)^M :=
      (Fintype.sum_pow (fun η : PhaseHistory A n => z^(afterPhases U S n η).card) M).symm
    _ ≤ _ := by
      apply pow_le_pow_left₀
      · exact Finset.sum_nonneg (fun _ _ => pow_nonneg hz _)
      · exact phase_moment_bound U S n z hz hz1

def coverageEvent {A : Type*} [Fintype A] {n M : ℕ}
    (U : ℕ→Finset A) (S : Finset A) (t : ℕ) :
    Finset (Fin M→PhaseHistory A n) := by
  classical
  exact Finset.univ.filter (fun ω => totalUncovered U S ω ≤ t)

/-- Markov's inequality for the literal finite count, before union over
the at-most-10p lists. Keeping the factor (1/2)^t avoids divisions. -/
theorem fixed_coverage_event_moment {A : Type*} [Fintype A] [Nonempty A]
    (U : ℕ→Finset A) (S : Finset A) (n M t : ℕ) :
    ((coverageEvent (n:=n) (M:=M) U S t).card : ℝ)*(1/2)^t ≤
      ((Fintype.card (PhaseHistory A n) : ℝ) *
        (1-theta U n/2)^S.card)^M := by
  classical
  let B := coverageEvent (n:=n) (M:=M) U S t
  have hpoint (ω : Fin M→PhaseHistory A n) (hω : ω∈B) :
      (1/2:ℝ)^t ≤ (1/2:ℝ)^(totalUncovered U S ω) := by
    have ht := (Finset.mem_filter.mp hω).2
    have hp : (2:ℝ)^(totalUncovered U S ω) ≤ (2:ℝ)^t :=
      pow_le_pow_right₀ (by norm_num) ht
    have hi : ((2:ℝ)^t)⁻¹ ≤ ((2:ℝ)^(totalUncovered U S ω))⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hp
    simpa only [one_div,inv_pow] using hi
  have hsum := Finset.sum_le_sum (s:=B) hpoint
  have hall : (∑ ω ∈ B, (1/2:ℝ)^(totalUncovered U S ω)) ≤
      ∑ ω : Fin M→PhaseHistory A n, (1/2:ℝ)^(totalUncovered U S ω) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hmgf := representative_moment U S n M (1/2) (by norm_num) (by norm_num)
  have he : (1-(1-(1/2:ℝ))*theta U n) = 1-theta U n/2 := by ring
  rw [he] at hmgf
  simpa [B] using hsum.trans (hall.trans hmgf)

end

end DoubleCritical.V2Coverage
