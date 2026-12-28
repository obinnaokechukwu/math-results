module

public import DoubleCritical.CoverageRestriction
public import DoubleCritical.CoverageConditioning
public import DoubleCritical.CoverageExposure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Literal product tail after restricting to the studied positions.
The phase draw at one position is uncovered precisely when every phase's
name is outside its selected set. The fraction is the exact product of
complementary phase fractions. The pre-conditioning tail bound then
applies to the actual full draw product, including the unused positions. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {P B : Type*} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable (S : P→Finset B)

noncomputable def uncoveredVectors : Finset (P→B) :=
  rectangle (fun π => (S π)ᶜ)

omit [DecidableEq P] in
theorem uncovered_vector_mem (f : P→B) :
    f∈uncoveredVectors S ↔ ∀ π,f π∉S π := by
  classical
  simp only [uncoveredVectors,rectangle,Fintype.mem_piFinset,Finset.mem_compl]

omit [DecidableEq P] in
theorem uncovered_vector_card :
    (uncoveredVectors S).card=(∏ π : P,(Fintype.card B-(S π).card)) := by
  classical
  simp only [uncoveredVectors,rectangle,Fintype.card_piFinset,Finset.card_compl]

theorem uncovered_vector_fraction (hB : 0<Fintype.card B)
    (hmax : ∀ π,(S π).card*36≤35*Fintype.card B)
    (hsum : 9*(∑ π,(S π).card)≤10*Fintype.card B) :
    (Fintype.card (P→B):ℝ)/100≤(uncoveredVectors S).card := by
  classical
  have hB' : (0:ℝ)<(Fintype.card B:ℝ) := by exact_mod_cast hB
  let a (π : P) : ℝ := ((S π).card:ℝ)/(Fintype.card B:ℝ)
  have hθ := uncovered_theta (Finset.univ : Finset P) a (by
    intro π _
    refine ⟨div_nonneg (Nat.cast_nonneg _) hB'.le,?_⟩
    apply (div_le_iff₀ hB').mpr
    have h₁ : ((S π).card:ℝ)*36≤35*(Fintype.card B:ℝ) := by exact_mod_cast hmax π
    linarith) (by
      unfold a
      have hsdiv : (∑ π : P,((S π).card:ℝ)/(Fintype.card B:ℝ)) =
          (∑ π : P,((S π).card:ℝ))/(Fintype.card B:ℝ) := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      rw [hsdiv]
      apply (div_le_iff₀ hB').mpr
      have h₁ : (9:ℝ)*(∑ π,((S π).card:ℝ))≤10*(Fintype.card B:ℝ) := by
        exact_mod_cast hsum
      linarith)
  have he (π : P) : 1-a π=((Fintype.card B-(S π).card:ℕ):ℝ)/(Fintype.card B:ℝ) := by
    unfold a
    rw [Nat.cast_sub (Finset.card_le_univ _)]
    field_simp [hB'.ne']
  simp_rw [he] at hθ
  rw [Finset.prod_div_distrib,←Nat.cast_prod,Finset.prod_const,Finset.card_univ,←Nat.cast_pow,
    ←uncovered_vector_card S,←Fintype.card_fun (α:=P) (β:=B)] at hθ
  have hp : (0:ℝ)<(Fintype.card (P→B):ℝ) := by
    rw [Fintype.card_fun (α:=P) (β:=B),Nat.cast_pow]
    positivity
  have hh := (le_div_iff₀ hp).mp hθ
  linarith

variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}
variable (f : Fin N ↪ X)

/-- Count all full independent draws with few uncovered observed positions.
The complement coordinates do not enter the event and appear as an exact
common multiplicity on both sides. -/
theorem restricted_coverage_tail (t : ℝ)
    (hθ : (Fintype.card (P→B):ℝ)/100≤(uncoveredVectors S).card) :
    ((restrictionEvent f (coverageFailure (N:=N) (uncoveredVectors S) t)).card:ℝ)≤
      (Fintype.card (X→P→B):ℝ)*Real.exp (t-N/200) := by
  classical
  have hn : Fintype.card (Fin N→P→B)=Fintype.card (P→B)^N := by
    rw [Fintype.card_fun (α:=Fin N) (β:=P→B),Fintype.card_fin]
  have htotal : Fintype.card (X→P→B)=
      Fintype.card (Fin N→P→B)*restrictionMultiplicity (Ω:=P→B) f := by
    simpa only [←Nat.card_eq_fintype_card] using restriction_total_card (Ω:=P→B) f
  have htotalR : (Fintype.card (X→P→B):ℝ)=
      (Fintype.card (P→B):ℝ)^N*(restrictionMultiplicity (Ω:=P→B) f:ℝ) := by
    calc
      _ = ((Fintype.card (Fin N→P→B)*restrictionMultiplicity (Ω:=P→B) f:ℕ):ℝ) :=
        congrArg (fun k : ℕ => (k:ℝ)) htotal
      _ = _ := by rw [hn,Nat.cast_mul,Nat.cast_pow]
  rw [restriction_event_card (Ω:=P→B) f,Nat.cast_mul]
  have htail := coverage_tail_count (uncoveredVectors S) N t hθ
  calc
    _ ≤ ((Fintype.card (P→B):ℝ)^N*Real.exp (t-N/200))*
        (restrictionMultiplicity (Ω:=P→B) f:ℝ) :=
      mul_le_mul_of_nonneg_right htail (Nat.cast_nonneg _)
    _ = ((Fintype.card (P→B):ℝ)^N*(restrictionMultiplicity (Ω:=P→B) f:ℝ))*
        Real.exp (t-N/200) := by ring
    _ = _ := congrArg (fun z : ℝ => z*Real.exp (t-N/200)) htotalR.symm

end
end DoubleCritical.FiniteExposure
