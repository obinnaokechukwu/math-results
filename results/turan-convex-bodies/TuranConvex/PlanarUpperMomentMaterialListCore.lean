module
public import TuranConvex.Interface
public import TuranConvex.PlanarUpperTangent
public import TuranConvex.PlanarUpperBinomial
import all TuranConvex.PlanarUpperSlope
import all TuranConvex.PlanarUpperTangent
import all TuranConvex.PlanarUpperBinomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support
import all TuranConvex.Interface

public import TuranConvex.PlanarUpperMomentMaterialPanel

@[expose] public section
open MeasureTheory
open scoped BigOperators ENNReal
namespace TuranConvex

def bVInt (i : Fin 4) : ℤ × ℤ × ℤ × ℕ :=
  ![(1,0,0,3),(1,2,-1,6),(13,-4,0,24),(-3,4,-1,6)] i

def bListAt (u : List ℤ) (n : ℕ) : ℤ := (u[n]?).getD 0

def bAdvance (a b c : ℤ) (u : List ℤ) : List ℤ :=
  (List.range (u.length+2)).map fun n ↦
    a*bListAt u n + (if 1≤n then b*bListAt u (n-1) else 0) +
      (if 2≤n then c*bListAt u (n-2) else 0)

def bCoeffs (i : Fin 4) : ℕ → List ℤ
  | 0 => [1]
  | j+1 => let (a,b,c,_) := bVInt i; bAdvance a b c (bCoeffs i j)

def bListSum {R : Type*} [AddMonoid R] (n : ℕ) (f : ℕ → R) : R :=
  ((List.range n).map f).sum

theorem bListSum_eq {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    bListSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [bListSum]
  | succ n ih =>
    unfold bListSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

def bListPrimitive (u : List ℤ) (m : ℕ) (l r : ℚ) : ℚ :=
  bListSum u.length (fun n ↦ (bListAt u n : ℚ) *
    (r^(m+n+1)-l^(m+n+1))/((m+n+1 : ℕ):ℚ))

def bCoeffQuad (i : Fin 4) (k m : ℕ) : ℚ :=
  (2/3:ℚ)^k * ∑ j ∈ Finset.range 33, ((k+j-1).choose j : ℚ) *
    bListPrimitive (bCoeffs i j) m (bPanelLeft i) (bPanelRight i) / ((bVInt i).2.2.2 : ℚ)^j

def bCompLower (k m : ℕ) : ℚ :=
  (2 : ℚ)^k/((3:ℚ)^(k-m-1)*((k-m-1 : ℕ):ℚ)) + ∑ i : Fin 4, bCoeffQuad i k m

noncomputable def bListPoly (u : List ℤ) : Polynomial ℚ :=
  ∑ n ∈ Finset.range u.length, Polynomial.monomial n (bListAt u n : ℚ)

theorem bListAt_zero {u : List ℤ} {n : ℕ} (hn : u.length ≤ n) :
    bListAt u n = 0 := by
  unfold bListAt
  simp [List.getElem?_eq_none_iff.mpr hn]

theorem bListPoly_coeff (u : List ℤ) (n : ℕ) :
    (bListPoly u).coeff n = (bListAt u n : ℚ) := by
  unfold bListPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hn : n < u.length
  · rw [ite_eq_left hn]
  · simp [hn, bListAt_zero (le_of_not_gt hn)]

theorem bAdvance_at (a b c : ℤ) (u : List ℤ) (n : ℕ) :
    bListAt (bAdvance a b c u) n =
      a*bListAt u n + (if 1≤n then b*bListAt u (n-1) else 0) +
        (if 2≤n then c*bListAt u (n-2) else 0) := by
  by_cases hn : n < u.length+2
  · unfold bListAt bAdvance
    rw [List.getElem?_map, List.getElem?_range hn]
    rfl
  · have hu : u.length+2 ≤ n := le_of_not_gt hn
    have hm : (bAdvance a b c u).length ≤ n := by
      simpa [bAdvance] using hu
    rw [bListAt_zero hm,
      bListAt_zero (show u.length ≤ n by omega),
      bListAt_zero (show u.length ≤ n-1 by omega),
      bListAt_zero (show u.length ≤ n-2 by omega)]
    simp

noncomputable def bIntPoly (i : Fin 4) : Polynomial ℚ :=
  let (a,b,c,_) := bVInt i
  Polynomial.C (a:ℚ) + Polynomial.C (b:ℚ)*Polynomial.X + Polynomial.C (c:ℚ)*Polynomial.X^2

theorem bListPoly_advance (a b c : ℤ) (u : List ℤ) :
    bListPoly (bAdvance a b c u) =
      (Polynomial.C (a:ℚ) + Polynomial.C (b:ℚ)*Polynomial.X + Polynomial.C (c:ℚ)*Polynomial.X^2)*bListPoly u := by
  ext n
  rw [bListPoly_coeff, bAdvance_at]
  have hX := Polynomial.coeff_X_pow_mul' (bListPoly u) 1 n
  rw [pow_one] at hX
  simp only [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    hX, Polynomial.coeff_X_pow_mul', bListPoly_coeff]
  by_cases h1 : 1 ≤ n <;> by_cases h2 : 2 ≤ n <;>
    simp only [h1,h2, ite_true, ite_false, mul_zero, Int.cast_zero, Int.cast_mul, Int.cast_add]

theorem bListPoly_coeffs (i : Fin 4) (j : ℕ) :
    bListPoly (bCoeffs i j) = bIntPoly i^j := by
  induction j with
  | zero =>
    ext n
    by_cases hn : n = 0
    · subst n
      simp [bCoeffs, bListPoly_coeff, bListAt]
    · have h : ([1] : List ℤ).length ≤ n := by simp; omega
      rw [bCoeffs, pow_zero, bListPoly_coeff, bListAt_zero h, Int.cast_zero,
        Polynomial.coeff_one, ite_eq_right hn]
  | succ j ih =>
    rcases e : bVInt i with ⟨a,b,c,d⟩
    simp only [bCoeffs, e, bListPoly_advance, ih, pow_succ']
    simp [bIntPoly, e, pow_two]

end TuranConvex
