module
public import SharpSparseBases.AlgorithmGreedy
import Mathlib.Tactic

/-! # Executable coefficient scores under partial assignments -/
@[expose] public section
namespace SharpSparseBases.Algorithm

/-- No unassigned slot is enumerated together with another slot by the
actual program: each position independently forms one averaged factor. -/
def sampleOf {α : Type*} (terms : α → Factor)
    (pre : List α) (supports : List (List α)) : Sample :=
  (pre.map fun x => [terms x]) ++ (supports.map fun xs => xs.map terms)

theorem completions_map {α : Type*} (terms : α → Factor)
    (supports : List (List α)) :
    completions (supports.map fun xs => xs.map terms) =
      (draws supports).map (List.map terms) := by
  induction supports with
  | nil => rfl
  | cons s ss ih =>
    simp [completions,draws,ih,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem completions_sampleOf {α : Type*} (terms : α → Factor)
    (pre : List α) (supports : List (List α)) :
    completions (sampleOf terms pre supports) =
      (draws supports).map (fun xs => (pre ++ xs).map terms) := by
  induction pre with
  | nil => simpa [sampleOf] using completions_map terms supports
  | cons x pre ih =>
    simp only [sampleOf,List.map_cons,List.cons_append,completions,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    rw [show (pre.map (fun x => [terms x]) ++ supports.map fun xs => xs.map terms) =
      sampleOf terms pre supports from rfl,ih]
    simp [List.map_map,Function.comp_def]

theorem denominator_sampleOf {α : Type*} (terms : α → Factor)
    (pre : List α) (supports : List (List α)) :
    denominator (sampleOf terms pre supports) = sampleSize supports := by
  rw [←completions_length,completions_sampleOf,List.length_map,draws_length]

/-- Actual rational conditional coefficient for a column-word prefix. -/
def evalCoefficient {α : Type*} (terms : α → Factor) (caps q : Degree)
    (pre : List α) (supports : List (List α)) : ℚ :=
  conditionalCoefficient (sampleOf terms pre supports) caps q

def realizedCoefficient {α : Type*} (terms : α → Factor) (q : Degree)
    (word : List α) : ℚ :=
  expansionCoeff (word.map terms) q

private theorem cast_sum_rat (xs : List ℕ) :
    ((xs.sum : ℕ) : ℚ) = (xs.map fun x => (x : ℚ)).sum := by
  induction xs <;> simp_all

theorem evalCoefficient_exact {α : Type*} (terms : α → Factor) (caps q : Degree)
    (hq : BoundedDegree caps q) (pre : List α) (supports : List (List α)) :
    evalCoefficient terms caps q pre supports =
      expectation (realizedCoefficient terms q) pre supports := by
  rw [evalCoefficient,conditionalCoefficient,conditionalNumerator,coefficientDP_correct _ _ _ hq,
    aggregate_coeff_eq_sum,denominator_sampleOf,completions_sampleOf,cast_sum_rat]
  simp [expectation,realizedCoefficient,List.map_map,Function.comp_def,← List.map_eq_flatMap]

/-- A signed score consists of a finite list of rational multipliers of
literal product coefficients. Negative pair-penalty terms are allowed. -/
structure CoefficientTerm (α : Type*) where
  multiplier : ℚ
  caps : Degree
  query : Degree
  factors : α → Factor
  bounded : BoundedDegree caps query

def realizedScore {α : Type*} (terms : List (CoefficientTerm α)) (word : List α) : ℚ :=
  (terms.map fun t => t.multiplier * realizedCoefficient t.factors t.query word).sum

def evalScore {α : Type*} (terms : List (CoefficientTerm α))
    (pre : List α) (supports : List (List α)) : ℚ :=
  (terms.map fun t => t.multiplier * evalCoefficient t.factors t.caps t.query pre supports).sum

private theorem sum_map_addRat {α : Type*} (l : List α) (f g : α → ℚ) :
    (l.map fun x => f x+g x).sum = (l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem sum_map_mulRat {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    (l.map fun x => c*f x).sum = c*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

theorem expectation_add {α : Type*} (f g : List α → ℚ)
    (pre : List α) (supports : List (List α)) :
    expectation (fun word => f word + g word) pre supports =
      expectation f pre supports + expectation g pre supports := by
  simp only [expectation,sum_map_addRat,add_div]

theorem expectation_mul {α : Type*} (c : ℚ) (f : List α → ℚ)
    (pre : List α) (supports : List (List α)) :
    expectation (fun word => c * f word) pre supports =
      c * expectation f pre supports := by
  simp only [expectation,sum_map_mulRat,mul_div_assoc]

theorem evalScore_exact {α : Type*} (terms : List (CoefficientTerm α))
    (pre : List α) (supports : List (List α)) :
    evalScore terms pre supports = expectation (realizedScore terms) pre supports := by
  induction terms with
  | nil => simp [evalScore,expectation,realizedScore]
  | cons t ts ih =>
    simp only [evalScore,List.map_cons,List.sum_cons] at *
    rw [evalCoefficient_exact _ _ _ t.bounded,ih]
    change _ = expectation (fun word => t.multiplier *
      realizedCoefficient t.factors t.query word + realizedScore ts word) pre supports
    rw [expectation_add,expectation_mul]

/-- Deterministic choice via the actual coefficient evaluator; no
unimplemented conditional score oracle is present. -/
def chooseScore {α : Type*} (terms : List (CoefficientTerm α))
    (pre : List α) (supports : List (List α)) : Option (List α) :=
  select (evalScore terms) pre supports

theorem chooseScore_correct {α : Type*} (terms : List (CoefficientTerm α))
    (pre : List α) (supports : List (List α)) (hne : AllNonempty supports) :
    ∃ word, chooseScore terms pre supports = some word ∧
      word ∈ (draws supports).map (pre ++ ·) ∧
      evalScore terms pre supports ≤ realizedScore terms word := by
  rw [evalScore_exact]
  exact select_preserves _ _ (fun p ss _ => evalScore_exact terms p ss) pre supports hne

end SharpSparseBases.Algorithm
