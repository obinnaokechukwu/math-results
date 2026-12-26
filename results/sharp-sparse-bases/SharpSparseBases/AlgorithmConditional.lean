module
public import SharpSparseBases.AlgorithmExpansion
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat

/-! # Conditional coefficient expectations over independent finite draws

A position's support is a list of its equally likely outcomes. Already
fixed positions have singleton supports. Repetition in a support list
is allowed: every listed outcome is counted, including multiplicities.
The localTerms factor associated to an outcome is built before averaging,
in particular when two rows test the same drawn column. -/

@[expose] public section
namespace SharpSparseBases.Algorithm

abbrev Position := List Factor
abbrev Sample := List Position

def aggregate (S : Sample) : List Factor := S.map List.flatten

def completions : Sample → List (List Factor)
  | [] => [[]]
  | p :: ps => p.flatMap fun f => (completions ps).map (f :: ·)

/-- Product of the numbers of equally likely outcomes at each position. -/
def denominator (S : Sample) : ℕ := (S.map List.length).prod

theorem completions_length (S : Sample) : (completions S).length = denominator S := by
  induction S with
  | nil => rfl
  | cons p ps ih => simp [completions,denominator,List.length_flatMap,ih,List.sum_replicate]

def convolve (f : Factor) (q : Degree) (g : Degree → ℕ) : ℕ :=
  (f.map fun (a,c) => match subtractDegree q a with
    | none => 0
    | some z => c * g z).sum

theorem expansionCoeff_cons (f : Factor) (fs : List Factor) (q : Degree) :
    expansionCoeff (f :: fs) q = convolve f q (expansionCoeff fs) := rfl

private theorem sum_map_add' {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sum_map_mul' {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_map_flatMap' {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem convolve_flatten (p : Position) (q : Degree) (g : Degree → ℕ) :
    convolve p.flatten q g = (p.map fun f => convolve f q g).sum := by
  induction p with
  | nil => rfl
  | cons f p ih => simp [convolve,List.flatten_cons,List.map_append,List.sum_append] at *
                   rw [ih]

theorem convolve_sum {α : Type*} (f : Factor) (q : Degree) (l : List α)
    (g : α → Degree → ℕ) :
    convolve f q (fun z => (l.map fun x => g x z).sum) =
      (l.map fun x => convolve f q (g x)).sum := by
  induction f with
  | nil =>
    simp [convolve]
  | cons m f ih =>
    obtain ⟨a,c⟩ := m
    change (match subtractDegree q a with | none => 0 | some z => c * (l.map fun x => g x z).sum)
      + convolve f q (fun z => (l.map fun x => g x z).sum) =
      (l.map fun x => (match subtractDegree q a with | none => 0 | some z => c * g x z)
        + convolve f q (g x)).sum
    rw [sum_map_add',ih]
    cases h : subtractDegree q a with
    | none => simp
    | some z =>
      rw [sum_map_mul']

theorem convolve_congr (f : Factor) (q : Degree) {g g' : Degree → ℕ}
    (h : ∀ z, g z = g' z) : convolve f q g = convolve f q g' := by
  rw [funext h]

/-- Summing the independent questions at each position before convolution
gives exactly the sum of the completed-product coefficients. -/
theorem aggregate_coeff_eq_sum (S : Sample) (q : Degree) :
    expansionCoeff (aggregate S) q =
      ((completions S).map fun fs => expansionCoeff fs q).sum := by
  induction S generalizing q with
  | nil => simp [aggregate,completions]
  | cons p ps ih =>
    change convolve p.flatten q (expansionCoeff (aggregate ps)) =
      (((p.flatMap fun f => (completions ps).map (f :: ·))).map
        fun fs => expansionCoeff fs q).sum
    rw [convolve_flatten,sum_map_flatMap']
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    rw [convolve_congr _ _ ih,convolve_sum]
    simp only [List.map_map,Function.comp_def,expansionCoeff_cons]

/-- Integer numerator computed by the actual truncated coefficient table. -/
def conditionalNumerator (S : Sample) (caps q : Degree) : ℕ :=
  lookup (coefficientDP caps (aggregate S)) q

theorem conditionalNumerator_correct (S : Sample) (caps q : Degree)
    (hq : BoundedDegree caps q) :
    conditionalNumerator S caps q =
      ((completions S).map fun fs => termCoeff q (expandedTerms caps.length fs)).sum := by
  rw [conditionalNumerator,coefficientDP_correct _ _ _ hq,aggregate_coeff_eq_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro fs _
  exact expansionCoeff_eq_expandedTerms _ _ _ (boundedDegree_length hq)

/-- The exact rational expectation. No floating-point or randomness is used
in this calculation. A denominator zero is excluded by the source experiment. -/
def conditionalCoefficient (S : Sample) (caps q : Degree) : ℚ :=
  (conditionalNumerator S caps q : ℚ) / (denominator S : ℚ)

theorem conditionalCoefficient_correct (S : Sample) (caps q : Degree)
    (hq : BoundedDegree caps q) :
    conditionalCoefficient S caps q =
      ((((completions S).map fun fs => termCoeff q (expandedTerms caps.length fs)).sum : ℕ) : ℚ) /
        ((completions S).length : ℚ) := by
  rw [conditionalCoefficient,conditionalNumerator_correct _ _ _ hq,completions_length]

/-- The source's partial assignment law: a fixed draw uses a singleton
support, not an independently resampled occurrence. -/
def positionOf {α : Type*} (outcomes : List α) (fixed : Option α)
    (localTerms : α → Factor) : Position :=
  match fixed with
  | none => outcomes.map localTerms
  | some x => [localTerms x]

theorem positionOf_unfixed_length {α : Type*} (outcomes : List α) (localTerms : α → Factor) :
    (positionOf outcomes none localTerms).length = outcomes.length := by simp [positionOf]

theorem positionOf_fixed_length {α : Type*} (outcomes : List α) (x : α) (localTerms : α → Factor) :
    (positionOf outcomes (some x) localTerms).length = 1 := rfl

end SharpSparseBases.Algorithm
