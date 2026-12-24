module
public import TuranConvex.ManuscriptBoasKacFejerLinearPowerReverse
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Domain

namespace TuranConvex
open Polynomial

public theorem manuscript_fejer_reciprocal_root_multiplicity_le
    {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (Q : K[X])
    (hQ0 : Q ≠ 0) (hdeg : Q.natDegree ≤ n)
    (hQ : (Q.reflect n).map σ.toRingHom = Q)
    (a : K) (ha : a ≠ 0) :
    Q.rootMultiplicity a ≤ Q.rootMultiplicity ((σ a)⁻¹) := by
  let m := Q.rootMultiplicity a
  let L : K[X] := X - C a
  have hL : L ≠ 0 := X_sub_C_ne_zero a
  have hL₁ : L.natDegree ≤ 1 := natDegree_X_sub_C_le a
  obtain ⟨T,hQT⟩ := pow_rootMultiplicity_dvd Q a
  change Q = L^m * T at hQT
  have hT₀ : T ≠ 0 := fun h => hQ0 (by rw [hQT,h,mul_zero])
  have hLm : (L^m).natDegree = m := by
    change ((X - C a)^m).natDegree = m
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hsum : m + T.natDegree ≤ n := by
    rw [hQT, natDegree_mul (pow_ne_zero _ hL) hT₀, hLm] at hdeg
    exact hdeg
  have hm : m ≤ n := by omega
  have hT : T.natDegree ≤ n-m := by omega
  have hRev : Q.reflect n = (L.reflect 1)^m * T.reflect (n-m) := calc
    _ = Q.reflect (m+(n-m)) := congrArg (fun k : ℕ => Q.reflect k)
      (Nat.add_sub_of_le hm).symm
    _ = (L^m).reflect m * T.reflect (n-m) := by
      rw [hQT]
      exact reflect_mul _ _ hLm.le hT
    _ = _ := by rw [manuscript_fejer_reflect_power_of_degree_at_most_one L hL₁ m]
  have hLin :
      (L.reflect 1).map σ.toRingHom =
        C (σ (-a)) * (X - C ((σ a)⁻¹)) := by
    rw [show L.reflect 1 = C (-a) * (X - C a⁻¹) from manuscript_fejer_reflect_one_linear_factor a ha]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_inv₀,
      RingEquiv.coe_toRingHom]
  apply (le_rootMultiplicity_iff hQ0).2
  refine ⟨(C (σ (-a)))^m * (T.reflect (n-m)).map σ.toRingHom, ?_⟩
  calc
    Q = (Q.reflect n).map σ.toRingHom := hQ.symm
    _ = _ := by
      rw [hRev, Polynomial.map_mul, Polynomial.map_pow, hLin, mul_pow]
      ac_rfl

public theorem manuscript_fejer_reciprocal_root_multiplicity_eq
    {K : Type*} [Field K] (σ : K ≃+* K) (n : ℕ) (Q : K[X])
    (hσ : ∀ x, σ (σ x) = x) (hQ0 : Q ≠ 0) (hdeg : Q.natDegree ≤ n)
    (hQ : (Q.reflect n).map σ.toRingHom = Q)
    (a : K) (ha : a ≠ 0) :
    Q.rootMultiplicity a = Q.rootMultiplicity ((σ a)⁻¹) := by
  have hsa : σ a ≠ 0 := fun h => ha (σ.injective (h.trans (map_zero σ).symm))
  have hback := manuscript_fejer_reciprocal_root_multiplicity_le σ n Q hQ0 hdeg hQ
    (σ a)⁻¹ (inv_ne_zero hsa)
  have hfold : (σ ((σ a)⁻¹))⁻¹ = a := by rw [map_inv₀, hσ, inv_inv]
  rw [hfold] at hback
  exact Nat.le_antisymm
    (manuscript_fejer_reciprocal_root_multiplicity_le σ n Q hQ0 hdeg hQ a ha) hback

end TuranConvex
