module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Multiset
import TuranConvex.ManuscriptBoasKacFejerLinearPowerReverse

open Polynomial

namespace TuranConvex

public theorem manuscript_fejer_reflect_conjugate_product_of_nonzero_roots
    {K : Type*} [Field K] (σ : K ≃+* K) (S : Multiset K)
    (hS : ∀ a ∈ S, a ≠ 0) :
    (((S.map (fun a => X - C a)).prod).reflect S.card).map σ.toRingHom =
      C (S.map (fun a => σ (-a))).prod *
        (S.map (fun a => X - C ((σ a)⁻¹))).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    simp [reflect_one]
  | @cons a S ih =>
    have ha : a ≠ 0 := hS a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ S, x ≠ 0 := fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hL : (X - C a : K[X]).natDegree ≤ 1 := natDegree_X_sub_C_le a
    have hD : ((S.map (fun x => X - C x)).prod : K[X]).natDegree ≤ S.card :=
      (natDegree_multiset_prod_X_sub_C_eq_card S).le
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hRev :
        ((X - C a) * (S.map (fun x => X - C x)).prod : K[X]).reflect (S.card+1) =
          ((X - C a : K[X]).reflect 1) * ((S.map (fun x => X - C x)).prod).reflect S.card := by
      rw [Nat.add_comm S.card 1]
      exact reflect_mul _ _ hL hD
    rw [hRev, Polynomial.map_mul, ih hs,
      manuscript_fejer_reflect_one_linear_factor a ha]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_inv₀, RingEquiv.coe_toRingHom]
    rw [Polynomial.C_mul]
    ac_rfl

public theorem manuscript_fejer_paired_actual_roots_give_reciprocal_product
    {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (Q : K[X])
    (hRootProduct : Q.roots.card = Q.natDegree ∧
      Q = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod)
    (hdeg : Q.natDegree = 2*n) (hConst : Q.coeff 0 ≠ 0)
    (S : Multiset K) (hRoots : Q.roots = S + S.map (fun a => (σ a)⁻¹)) :
    ∃ q : K[X], ∃ lam : K, q.natDegree = n ∧
      Q = C lam * (q * (q.reflect n).map σ.toRingHom) := by
  let q := (S.map (fun a => X - C a)).prod
  let P := (S.map (fun a => X - C ((σ a)⁻¹))).prod
  let A := (S.map (fun a => σ (-a))).prod
  let lam := Q.leadingCoeff * A⁻¹
  have hQ₀ : Q ≠ 0 := by
    intro h
    exact hConst (by rw [h,coeff_zero])
  have hS (a : K) (ha : a ∈ S) : a ≠ 0 := by
    intro he
    subst a
    have hroot : (0 : K) ∈ Q.roots := by
      rw [hRoots]
      exact Multiset.mem_add.mpr (Or.inl ha)
    have hEval : Q.eval 0 = 0 := (mem_roots hQ₀).mp hroot
    exact hConst ((coeff_zero_eq_eval_zero Q).trans hEval)
  have hA₀ : A ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨a,ha,hσ⟩ := Multiset.mem_map.mp h
    have hn : -a = 0 := σ.injective (hσ.trans (map_zero σ).symm)
    exact hS a ha (neg_eq_zero.mp hn)
  have hCard := congrArg Multiset.card hRoots
  rw [hRootProduct.1, hdeg, Multiset.card_add, Multiset.card_map] at hCard
  have hSn : S.card = n := by omega
  have hq : q.natDegree = n := (natDegree_multiset_prod_X_sub_C_eq_card S).trans hSn
  have hR : (q.reflect n).map σ.toRingHom = C A * P := by
    rw [← hSn]
    exact manuscript_fejer_reflect_conjugate_product_of_nonzero_roots σ S hS
  have hFactor : Q = C Q.leadingCoeff * (q*P) := by
    calc
      _ = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod := hRootProduct.2
      _ = _ := by simp only [hRoots, Multiset.map_add, Multiset.map_map, Multiset.prod_add, q, P, Function.comp_def]
  have hC : C lam * C A = (C Q.leadingCoeff : K[X]) := by
    rw [← Polynomial.C_mul]
    apply congrArg C
    change (Q.leadingCoeff * A⁻¹)*A = Q.leadingCoeff
    rw [mul_assoc, inv_mul_cancel₀ hA₀, mul_one]
  refine ⟨q,lam,hq,?_⟩
  rw [hR]
  exact hFactor.trans ((congrArg (fun x : K[X] => x*(q*P)) hC.symm).trans (by ac_rfl))

end TuranConvex
