module
public import SharpSparseBases.AlgorithmUniformDraws
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked

def Jmean {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : ℚ :=
  evalScore (Jterms g k I marks) [] (columnSupports b N)

def Kmean {R C N : ℕ} (b k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : ℚ :=
  evalScore (Kterms k I marks) [] (columnSupports b N)

theorem Jmean_exact {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (Jmean b g k I marks : ℝ) = average (fun Y : WeightedMarked.Sample N b=>Jprime g k I marks Y) := by
  rw [Jmean,evalScore_exact,uniform_expectation]
  simp_rw [Jterms_realized]

theorem Kmean_exact {R C N : ℕ} (b k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) :
    (Kmean b k I marks : ℝ) = average (fun Y : WeightedMarked.Sample N b=>K k I marks Y) := by
  rw [Kmean,evalScore_exact,uniform_expectation]
  simp_rw [Kterms_realized]

def signedTerms {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : List (CoefficientTerm (ColumnToken b N)) :=
  scaleTerms (2*Kmean b k I marks) (Jterms g k I marks) ++
  scaleTerms (-Jmean b g k I marks) (Kterms k I marks)

def weightedChoice {R C N : ℕ} (b g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) : Option (List (ColumnToken b N)) :=
  chooseScore (signedTerms b g k I marks) [] (columnSupports b N)

theorem signedTerms_exact {R C N b : ℕ} (g k : ℕ) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (Y : WeightedMarked.Sample N b) :
    (realizedScore (signedTerms b g k I marks) (tokenWord Y) : ℝ) =
      2*average (fun W : WeightedMarked.Sample N b=>K k I marks W)*Jprime g k I marks Y -
      average (fun W : WeightedMarked.Sample N b=>Jprime g k I marks W)*K k I marks Y := by
  rw [signedTerms,realizedScore_append,realizedScore_scale,realizedScore_scale]
  push_cast
  rw [Jmean_exact,Kmean_exact,Jterms_realized,Kterms_realized]
  ring

/-- Literal deterministic conditional-expectation choice satisfies the
manuscript's signed score. No complete sample enumeration in the program. -/
theorem weightedChoice_score {R C N : ℕ} (hN : 0<N) (b g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C)) :
    ∃ Y : WeightedMarked.Sample N b, weightedChoice b g k I marks = some (tokenWord Y) ∧
      average (fun W : WeightedMarked.Sample N b=>Jprime g k I marks W) *
      average (fun W : WeightedMarked.Sample N b=>K k I marks W) ≤
      2*average (fun W : WeightedMarked.Sample N b=>K k I marks W)*Jprime g k I marks Y -
      average (fun W : WeightedMarked.Sample N b=>Jprime g k I marks W)*K k I marks Y := by
  obtain ⟨word,hw,hm,he⟩ := chooseScore_correct (signedTerms b g k I marks)
    [] (columnSupports b N) (columnSupports_nonempty b N hN)
  simp at hm
  obtain ⟨Y,rfl⟩ := (columnDraws_mem _ _ _).mp hm
  refine ⟨Y,hw,?_⟩
  have hr : (evalScore (signedTerms b g k I marks) [] (columnSupports b N) : ℝ) ≤
      (realizedScore (signedTerms b g k I marks) (tokenWord Y) : ℝ) := by exact_mod_cast he
  rw [evalScore_exact,uniform_expectation,signedTerms_exact] at hr
  simp_rw [signedTerms_exact] at hr
  rw [average_sub,average_mul_const,average_mul_const] at hr
  linarith

end SharpSparseBases.Algorithm
