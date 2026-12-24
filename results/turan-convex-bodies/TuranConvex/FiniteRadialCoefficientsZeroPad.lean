module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Embedding

open scoped BigOperators

namespace TuranConvex

/-- Extend one finite radial coefficient list by zero to a common
degree. Every weighted finite moment sum is preserved exactly. -/
public theorem finite_radial_coefficients_zero_pad
    (n r : ℕ) (h : n≤r) (c : Fin n → ℝ) :
    ∃ C : Fin r → ℝ,
      (∀ k, n≤k.val → C k=0) ∧
      (∀ k : Fin n, C (Fin.castLE h k)=c k) ∧
      (∀ f : ℕ → ℝ, (∑ k:Fin r,C k*f k.val)=∑ k:Fin n,c k*f k.val) := by
  classical
  let C (k : Fin r) := if hk : k.val<n then c ⟨k.val,hk⟩ else 0
  have hzero (k : Fin r) (hk : n≤k.val) : C k=0 :=
    dite_eq_right (Nat.not_lt.mpr hk)
  have hcopy (k : Fin n) : C (Fin.castLE h k)=c k := by
    dsimp only [C]
    exact dite_eq_left k.isLt
  refine ⟨C,hzero,hcopy,?_⟩
  intro f
  let s := (Finset.univ : Finset (Fin n)).map (Fin.castLEEmb h)
  have hs : s ⊆ (Finset.univ : Finset (Fin r)) := Finset.subset_univ _
  have hOut (k : Fin r) (hk : k∉s) : n≤k.val := by
    by_contra hlt
    have hh : k.val<n := Nat.lt_of_not_ge hlt
    exact hk (Finset.mem_map.mpr ⟨⟨k.val,hh⟩,Finset.mem_univ _,Fin.ext rfl⟩)
  calc
    (∑ k:Fin r,C k*f k.val) = ∑ k∈s,C k*f k.val := by
      symm
      apply Finset.sum_subset hs
      intro k _ hk
      rw [hzero k (hOut k hk),zero_mul]
    _ = ∑ k:Fin n,c k*f k.val := by
      dsimp only [s]
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      change C (Fin.castLE h k)*f k.val = c k*f k.val
      rw [hcopy]

end TuranConvex
