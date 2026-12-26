module
public import SharpSparseBases.AlgorithmScore
import Mathlib.Tactic

/-! # Unreduced exact rational arithmetic for polynomial-size scores
No gcd normalization is needed for score comparisons: represent the
signed numerator and positive denominator explicitly. The declarations
prove source rational refinement; standard bit-machine lowering is separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm

structure Fraction where
  numerator : ℤ
  denominator : ℕ
  positive : 0<denominator

def Fraction.value (x : Fraction) : ℚ := x.numerator / (x.denominator : ℚ)

def Fraction.add (x y : Fraction) : Fraction :=
  ⟨x.numerator*y.denominator+y.numerator*x.denominator,
    x.denominator*y.denominator,Nat.mul_pos x.positive y.positive⟩

def Fraction.mul (x y : Fraction) : Fraction :=
  ⟨x.numerator*y.numerator,x.denominator*y.denominator,Nat.mul_pos x.positive y.positive⟩

def Fraction.neg (x : Fraction) : Fraction :=
  ⟨-x.numerator,x.denominator,x.positive⟩

def Fraction.le (x y : Fraction) : Bool :=
  decide (x.numerator*y.denominator≤y.numerator*x.denominator)

def Fraction.zero : Fraction := ⟨0,1,by decide⟩

theorem Fraction.value_add (x y : Fraction) : (x.add y).value=x.value+y.value := by
  have hx : (x.denominator:ℚ)≠0 := by exact_mod_cast x.positive.ne'
  have hy : (y.denominator:ℚ)≠0 := by exact_mod_cast y.positive.ne'
  unfold value add
  push_cast
  field_simp

theorem Fraction.value_mul (x y : Fraction) : (x.mul y).value=x.value*y.value := by
  simp [value,mul,mul_div_mul_comm]

theorem Fraction.value_neg (x : Fraction) : x.neg.value= -x.value := by simp [neg,value,neg_div]

theorem Fraction.le_exact (x y : Fraction) : x.le y=true ↔ x.value≤y.value := by
  have hx : 0<(x.denominator:ℚ) := by exact_mod_cast x.positive
  have hy : 0<(y.denominator:ℚ) := by exact_mod_cast y.positive
  unfold le value
  rw [decide_eq_true_eq,div_le_div_iff₀ hx hy]
  exact_mod_cast (show x.numerator*y.denominator≤y.numerator*x.denominator ↔ _ from Iff.rfl)

def Fraction.sum : List Fraction→Fraction
  | []=>zero
  | x::xs=>x.add (sum xs)

theorem Fraction.value_sum (xs : List Fraction) :
    (Fraction.sum xs).value=(xs.map Fraction.value).sum := by
  induction xs with
  | nil=>simp [Fraction.sum,Fraction.zero,Fraction.value]
  | cons x xs ih=>simp [Fraction.sum,Fraction.value_add,ih]

theorem Fraction.denominator_sum (xs : List Fraction) :
    (Fraction.sum xs).denominator=(xs.map Fraction.denominator).prod := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [Fraction.sum,Fraction.add,ih]

def Fraction.Fits (w : ℕ) (x : Fraction) : Prop :=
  x.numerator.natAbs≤2^w ∧ x.denominator≤2^w

theorem Fraction.add_fits {w v : ℕ} {x y : Fraction}
    (hx : x.Fits w) (hy : y.Fits v) : (x.add y).Fits (w+v+1) := by
  unfold Fits add at *
  have h1 : (x.numerator*y.denominator).natAbs≤2^(w+v) := by
    simpa [Int.natAbs_mul,pow_add] using Nat.mul_le_mul hx.1 hy.2
  have h2 : (y.numerator*x.denominator).natAbs≤2^(w+v) := by
    simpa [Int.natAbs_mul,pow_add,mul_comm] using Nat.mul_le_mul hy.1 hx.2
  constructor
  · exact (Int.natAbs_add_le _ _).trans (by rw [pow_succ]; omega)
  · have h := Nat.mul_le_mul hx.2 hy.2
    change x.denominator*y.denominator≤2^(w+v+1)
    rw [pow_succ,pow_add]
    omega

theorem Fraction.sum_fits {w : ℕ} (xs : List Fraction) (h : ∀ x∈xs,x.Fits w) :
    (Fraction.sum xs).Fits (xs.length*(w+1)) := by
  induction xs with
  | nil=>simp [Fraction.sum,Fraction.zero,Fraction.Fits]
  | cons x xs ih=>
    have ht := ih (fun x hx=>h x (by simp [hx]))
    have ha := Fraction.add_fits (h x (by simp)) ht
    change (x.add (Fraction.sum xs)).Fits ((x::xs).length*(w+1))
    rw [show (x::xs).length*(w+1)=w+xs.length*(w+1)+1 by simp [Nat.add_mul];omega]
    exact ha

end SharpSparseBases.Algorithm
