module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.BigOperators.Ring.Multiset
import TuranConvex.ManuscriptBoasKacFTAElementaryComplexRoot

open Polynomial

namespace TuranConvex

public theorem manuscript_actual_elementary_complex_polynomial_root_product
    (p : ℂ[X]) (hp : p ≠ 0) :
    p.roots.card = p.natDegree ∧
      p = C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod := by
  have H : ∀ n : ℕ, ∀ q : ℂ[X], q.natDegree = n → q ≠ 0 →
      q.roots.card = q.natDegree ∧
        q = C q.leadingCoeff * (q.roots.map (fun a => X - C a)).prod := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hDegree hq
      by_cases hn : n = 0
      · have hqdeg : q.natDegree = 0 := hDegree.trans hn
        have hqC : q = C q.leadingCoeff := by
          have hc := coeff_natDegree (p := q)
          rw [hqdeg] at hc
          exact (eq_C_of_natDegree_le_zero hqdeg.le).trans (congrArg C hc)
        have hr : q.roots = 0 := by rw [hqC,roots_C]
        refine ⟨?_,?_⟩
        · rw [hr,Multiset.card_zero,hqdeg]
        · rw [hr,Multiset.map_zero,Multiset.prod_zero,mul_one]
          exact hqC
      · have hn' : 0 < q.natDegree := hDegree.symm ▸ Nat.pos_of_ne_zero hn
        obtain ⟨z,hz⟩ := manuscript_actual_elementary_complex_polynomial_has_root q hn'
        obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr hz
        have hLin₀ : (X - C z : ℂ[X]) ≠ 0 := X_sub_C_ne_zero z
        have hT₀ : T ≠ 0 := fun h => hq (by rw [hT,h,mul_zero])
        have hD : q.natDegree = 1 + T.natDegree := by
          rw [hT,natDegree_mul hLin₀ hT₀,natDegree_X_sub_C]
        have hLt : T.natDegree < n := by omega
        obtain ⟨hCard,hFactor⟩ := ih T.natDegree hLt T rfl hT₀
        have hRoots : q.roots = {z} + T.roots := by
          rw [hT,roots_mul (mul_ne_zero hLin₀ hT₀),roots_X_sub_C]
        have hLc : q.leadingCoeff = T.leadingCoeff := by
          rw [hT,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul]
        refine ⟨?_,?_⟩
        · rw [hRoots,Multiset.card_add,Multiset.card_singleton,hCard,hD]
        have hMap : (q.roots.map (fun a => X - C a)).prod =
            (X - C z) * (T.roots.map (fun a => X - C a)).prod := by
          rw [hRoots,Multiset.map_add,Multiset.prod_add,Multiset.map_singleton,Multiset.prod_singleton]
        calc
          _ = (X - C z) * T := hT
          _ = (X - C z) * (C T.leadingCoeff * (T.roots.map (fun a => X - C a)).prod) :=
            congrArg (fun u => (X - C z) * u) hFactor
          _ = _ := by rw [hLc,hMap]; ac_rfl
  exact H p.natDegree p rfl hp

end TuranConvex
