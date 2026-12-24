module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.Ring

open Polynomial
open scoped ComplexConjugate

namespace TuranConvex

private noncomputable def feuDen (t : ℝ) : ℂ := 1 - (t : ℂ) * Complex.I

private theorem feuDen_ne (t : ℝ) : feuDen t ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [feuDen, Complex.sub_re, Complex.one_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, sub_zero, Complex.zero_re] at hr
  exact one_ne_zero hr

private noncomputable def feuCircle (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * Complex.I) / feuDen t

private theorem feuCircle_unit (t : ℝ) : ‖feuCircle t‖ = 1 := by
  have h : conj (feuDen t) = 1 + (t : ℂ) * Complex.I := by
    unfold feuDen
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
  rw [feuCircle, ← h, Complex.norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (feuDen_ne t))]

private theorem feuCircle_injective : Function.Injective feuCircle := by
  intro s t h
  change (1 + (s : ℂ) * Complex.I) / feuDen s =
    (1 + (t : ℂ) * Complex.I) / feuDen t at h
  have hcross := (div_eq_div_iff (feuDen_ne s) (feuDen_ne t)).mp h
  have hk : ((2 : ℂ) * Complex.I) * ((s : ℂ) - (t : ℂ)) = 0 := by
    calc
      _ = (1 + (s : ℂ) * Complex.I) * feuDen t -
        (1 + (t : ℂ) * Complex.I) * feuDen s := by unfold feuDen; ring
      _ = 0 := sub_eq_zero.mpr hcross
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (mul_ne_zero htwo Complex.I_ne_zero))

public theorem manuscript_fejer_polynomial_has_unit_circle_nonroot
    (q : ℂ[X]) (hq : q ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ q.eval z ≠ 0 := by
  classical
  by_contra h
  have hNat : Function.Injective (fun n : ℕ => feuCircle (n : ℝ)) :=
    feuCircle_injective.comp (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℝ)))
  have hi := Set.infinite_range_of_injective hNat
  apply hi
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro z hz
  obtain ⟨t,rfl⟩ := hz
  have hzero : q.eval (feuCircle t) = 0 := by
    by_contra hn
    exact h ⟨feuCircle t,feuCircle_unit t,hn⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hzero)

end TuranConvex
