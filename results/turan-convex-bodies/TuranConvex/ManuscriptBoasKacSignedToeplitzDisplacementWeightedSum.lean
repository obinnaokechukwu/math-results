module
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
import TuranConvex.ManuscriptBoasKacToeplitzDisplacement

open scoped BigOperators Finset

namespace TuranConvex

public theorem manuscript_toeplitz_signed_displacement_card (N : ℕ) (k : ℤ) :
    (((Finset.range N) ×ˢ (Finset.range N)).filter
      (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = k)).card = N - k.natAbs := by
  cases k with
  | ofNat k =>
    have hfilter : (((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = Int.ofNat k)) =
        (((Finset.range N) ×ˢ (Finset.range N)).filter
          (fun p : ℕ × ℕ => p.1 = p.2 + k)) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩
        rw [Int.ofNat_eq_natCast] at h
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, h⟩
        refine ⟨hp,?_⟩
        rw [Int.ofNat_eq_natCast]
        omega
    rw [hfilter]
    exact manuscript_toeplitz_displacement_right_card N k
  | negSucc k =>
    have hfilter : (((Finset.range N) ×ˢ (Finset.range N)).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = Int.negSucc k)) =
        (((Finset.range N) ×ˢ (Finset.range N)).filter
          (fun p : ℕ × ℕ => p.2 = p.1 + (k+1))) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, h⟩
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, by omega⟩
    rw [hfilter]
    exact manuscript_toeplitz_displacement_left_card N (k+1)

public theorem manuscript_toeplitz_signed_displacement_weighted_sum
    {R : Type*} [AddCommMonoid R] (N : ℕ) (a : ℤ → R) :
    (∑ p ∈ (Finset.range N) ×ˢ (Finset.range N), a ((p.1 : ℤ) - (p.2 : ℤ))) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (N-k.natAbs) • a k := by
  let S := (Finset.range N) ×ˢ (Finset.range N)
  let T := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  have hmap (p : ℕ × ℕ) (hp : p ∈ S) : g p ∈ T := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    have hi := Finset.mem_range.mp h₁
    have hj := Finset.mem_range.mp h₂
    apply Finset.mem_Icc.mpr
    change -(N : ℤ) ≤ (p.1 : ℤ)-(p.2 : ℤ) ∧ (p.1 : ℤ)-(p.2 : ℤ) ≤ (N : ℤ)
    omega
  calc
    _ = ∑ k ∈ T, ∑ p ∈ S.filter (fun p => g p = k), a (g p) :=
      (Finset.sum_fiberwise_of_maps_to (g := g) hmap (fun p => a (g p))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ _p ∈ S.filter (fun p => g p = k), a k := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by
          rw [Finset.sum_const]
          exact congrArg (fun n : ℕ => n • a k) (manuscript_toeplitz_signed_displacement_card N k)

end TuranConvex
