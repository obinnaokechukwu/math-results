module
public import SharpSparseBases.AlgorithmTwoGuarantee
public import SharpSparseBases.AlgorithmFraction
import Mathlib.Tactic

/-! # Shared denominator in direct h=2 score
All coefficient requests at a given future length use one exact positive
normalizer. Summing integer coefficients before division avoids denominator
growth and permits integer-only comparison. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {N : ℕ}

def firstTwoCoefficient (l k : ℕ) (f : Fin N→ℕ) (x : Fin N→ColumnKind) : ℕ :=
  lookup (coefficientDP [l,k-1] (List.ofFn fun j=>firstMultiplicityFactor l (f j) (x j))) [l,k-1]

def pairTwoCoefficient (l k : ℕ) (f : Fin N→ℕ) (x y : Fin N→ColumnKind) : ℕ :=
  lookup (coefficientDP [l,k-1,k-1] (List.ofFn fun j=>pairMultiplicityFactor l (f j) (x j) (y j))) [l,k-1,k-1]

def twoNormalizer (N l : ℕ) : ℕ := N^l*l.factorial^N

theorem twoNormalizer_pos (hN : 0<N) (l : ℕ) : 0<twoNormalizer N l := by unfold twoNormalizer; positivity

theorem factorial_bound_two (l : ℕ) : l.factorial≤2^(l*l) := by
  exact (Nat.factorial_le_pow l).trans (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le l)

theorem twoNormalizer_bound (N l : ℕ) : twoNormalizer N l≤2^(N*l+N*l*l) := by
  unfold twoNormalizer
  have hn := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : N≤2^N) l
  have hf := Nat.pow_le_pow_left (factorial_bound_two l) N
  rw [←Nat.pow_mul] at hn hf
  have h := Nat.mul_le_mul hn hf
  rw [←pow_add] at h
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

def twoJCount (rows : List (Fin N→ColumnKind)) (l k : ℕ) (f : Fin N→ℕ) : ℕ :=
  (rows.map (firstTwoCoefficient l k f)).sum

def twoKCount (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (l k : ℕ) (f : Fin N→ℕ) : ℕ :=
  (pairs.map fun xy=>pairTwoCoefficient l k f xy.1 xy.2).sum

private theorem list_cast_sum_div {A : Type} (xs : List A) (g : A→ℕ) (c d : ℚ) :
    (xs.map fun x=>c*(g x:ℚ)/d).sum=c*((xs.map g).sum:ℚ)/d := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [ih,add_div,mul_add]

theorem coeffCountScore_shared (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : ℚ) (l k : ℕ) (f : Fin N→ℕ) :
    coeffCountScore rows pairs weight l k f =
      (l.factorial:ℚ)*(weight*(twoJCount rows l k f:ℚ)-(twoKCount pairs l k f:ℚ))/(twoNormalizer N l:ℚ) := by
  unfold coeffCountScore twoJCount twoKCount
  simp only [firstMultiplicityDP,pairMultiplicityDP]
  change weight*(rows.map fun x=>(l.factorial:ℚ)*(firstTwoCoefficient l k f x:ℚ)/((N:ℚ)^l*(l.factorial:ℚ)^N)).sum -
    (pairs.map fun xy=>(l.factorial:ℚ)*(pairTwoCoefficient l k f xy.1 xy.2:ℚ)/((N:ℚ)^l*(l.factorial:ℚ)^N)).sum = _
  rw [list_cast_sum_div,list_cast_sum_div]
  unfold twoNormalizer
  push_cast
  ring

/-- Integer comparison at a fixed future length: no rational denominator or
factorial normalizer is needed for comparing two candidate prefix states. -/
def twoIntegerScore (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : Fraction) (l k : ℕ) (f : Fin N→ℕ) : ℤ :=
  weight.numerator*(twoJCount rows l k f:ℤ)-(weight.denominator:ℤ)*(twoKCount pairs l k f:ℤ)

theorem coeffCountScore_integer_le (hN : 0<N) (rows : List (Fin N→ColumnKind))
    (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) (weight : Fraction) (l k : ℕ) (f g : Fin N→ℕ) :
    coeffCountScore rows pairs weight.value l k f≤coeffCountScore rows pairs weight.value l k g ↔
      twoIntegerScore rows pairs weight l k f≤twoIntegerScore rows pairs weight l k g := by
  simp only [coeffCountScore_shared]
  have hd : 0<(twoNormalizer N l:ℚ) := by exact_mod_cast twoNormalizer_pos hN l
  have hf : 0<(l.factorial:ℚ) := by positivity
  rw [div_le_div_iff_of_pos_right hd,mul_le_mul_iff_of_pos_left hf]
  unfold Fraction.value twoIntegerScore
  have hw : 0<(weight.denominator:ℚ) := by exact_mod_cast weight.positive
  rw [←mul_le_mul_iff_of_pos_right hw]
  have he (A B : ℕ) : ((weight.numerator:ℚ)/weight.denominator*A-B)*weight.denominator =
      weight.numerator*A-(weight.denominator:ℚ)*B := by field_simp
  rw [he,he]
  norm_cast

theorem occurrenceCount_le_prefix {p : ℕ} (pre : Fin p→Fin N) (i : Fin N) : occurrenceCount pre i≤p := by
  unfold occurrenceCount
  simpa using Finset.card_le_card (Finset.filter_subset (fun j=>pre j=i) Finset.univ)

theorem bumpCount_bound {p : ℕ} (f : Fin N→ℕ) (hf : ∀ i,f i≤p) (j i : Fin N) : bumpCount f j i≤p+1 := by
  unfold bumpCount
  have hi := hf i
  split <;> omega

end SharpSparseBases.Algorithm
