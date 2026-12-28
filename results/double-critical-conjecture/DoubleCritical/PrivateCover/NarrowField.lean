module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import DoubleCritical.PrivateCover.BinaryScalar

/-!
# Narrow alternative: the actual root subfield of X^(2^j)-X

This exact source proposal retains the distinct original GaloisField
candidate. The latter's bundled Galois/norm results are not needed for
Lemma 3.1. Here we use the genuine Mathlib SplittingField construction,
show its roots form a subfield exactly as in the manuscript, and deduce
the cardinality from separability and splitting. Finrank follows from
the finite binary-vector-space cardinal formula. No assumed finite
field existence or cardinal is introduced. The root-set cardinal
argument and derivative identity follow Mathlib.FieldTheory.Finite.GaloisField
(Mathlib, Apache-2.0).
-/

@[expose] public section
namespace DoubleCritical.PrivateCover.Narrow
open Polynomial

noncomputable def binaryPolynomial (j : ℕ) : (ZMod 2)[X] :=
  X^(2^j)-X

abbrev SplittingBinary (j : ℕ) := (binaryPolynomial j).SplittingField

/-- The set of roots, inside an actual splitting field, is a subfield.
This is precisely the manuscript construction. -/
noncomputable def binaryRootSubfield (j : ℕ) : Subfield (SplittingBinary j) where
  carrier := {x | x^(2^j)=x}
  zero_mem' := by
    change (0:SplittingBinary j)^(2^j)=0
    exact zero_pow (Nat.ne_of_gt (pow_pos (by decide) _))
  one_mem' := one_pow _
  add_mem' := by
    intro x y hx hy
    change (x+y)^(2^j)=x+y
    change x^(2^j)=x at hx
    change y^(2^j)=y at hy
    rw [add_pow_char_pow,hx,hy]
  mul_mem' := by
    intro x y hx hy
    change (x*y)^(2^j)=x*y
    change x^(2^j)=x at hx
    change y^(2^j)=y at hy
    rw [mul_pow,hx,hy]
  neg_mem' := by
    intro x hx
    change (-x)^(2^j)= -x
    rw [CharTwo.neg_eq]
    exact hx
  inv_mem' := by
    intro x hx
    change (x⁻¹)^(2^j)=x⁻¹
    change x^(2^j)=x at hx
    rw [inv_pow,hx]

abbrev RootField (j : ℕ) := ↥(binaryRootSubfield j)

instance rootCharP (j : ℕ) : CharP (RootField j) 2 :=
  Subfield.charP (binaryRootSubfield j) 2

noncomputable instance rootAlgebra (j : ℕ) : Algebra (ZMod 2) (RootField j) :=
  ZMod.algebra _ 2

instance rootFiniteDimensional (j : ℕ) :
    FiniteDimensional (ZMod 2) (RootField j) := Module.Finite.of_finite

theorem binaryPolynomial_ne_zero (j : ℕ) (hj : j≠0) :
    binaryPolynomial j≠0 :=
  X_pow_sub_X_ne_zero (Nat.one_lt_pow hj (by decide))

/-- Derivative is -1 since 2 divides 2^j. -/
theorem binaryPolynomial_separable (j : ℕ) (hj : j≠0) :
    (binaryPolynomial j).Separable := by
  unfold binaryPolynomial
  have h : 2∣2^j := dvd_pow (dvd_refl 2) hj
  use 1, (X^(2^j)-X-1 : (ZMod 2)[X])
  rw [← CharP.cast_eq_zero_iff (ZMod 2)[X] 2] at h
  rw [derivative_sub,derivative_X_pow,derivative_X,C_eq_natCast,h]
  ring

/-- The subtype constructed above is exactly the root set, not
merely a field with a conjectured cardinality. -/
theorem binaryRootSet_eq (j : ℕ) (hj : j≠0) :
    (binaryPolynomial j).rootSet (SplittingBinary j) =
      (binaryRootSubfield j : Set (SplittingBinary j)) := by
  ext x
  rw [mem_rootSet_of_ne (binaryPolynomial_ne_zero j hj)]
  change aeval x (binaryPolynomial j)=0 ↔ x^(2^j)=x
  simp [binaryPolynomial,map_sub,sub_eq_zero]

theorem rootField_card (j : ℕ) (hj : j≠0) :
    Nat.card (RootField j)=2^j := by
  classical
  have hcard : Fintype.card ((binaryPolynomial j).rootSet (SplittingBinary j)) =
      (binaryPolynomial j).natDegree :=
    card_rootSet_eq_natDegree (binaryPolynomial_separable j hj)
      (SplittingField.splits (binaryPolynomial j))
  have hdeg : (binaryPolynomial j).natDegree=2^j :=
    natDegree_X_pow_sub_X (Nat.one_lt_pow hj (by decide))
  rw [← Nat.card_eq_fintype_card,binaryRootSet_eq j hj,hdeg] at hcard
  exact hcard

theorem rootField_finrank (j : ℕ) (hj : j≠0) :
    Module.finrank (ZMod 2) (RootField j)=j := by
  have h : Nat.card (RootField j)=2^Module.finrank (ZMod 2) (RootField j) := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),
      Nat.card_eq_fintype_card (α:=ZMod 2),ZMod.card]
  exact Nat.pow_right_injective (by decide : 1<2) (h.symm.trans (rootField_card j hj))

theorem two_pow_odd_mod_three (j : ℕ) (hj : Odd j) :
    (2^j)%3=2 := by
  rcases hj with ⟨k,rfl⟩
  have h4 (n : ℕ) : (4^n)%3=1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih]
  calc (2^(2*k+1))%3=(4^k*2)%3 := by
         rw [pow_add,pow_mul,pow_one,show (2 : ℕ)^2 = 4 by decide]
       _=2 := by rw [Nat.mul_mod,h4]

theorem odd_cube_coprime (j : ℕ) (hj : Odd j) :
    (2^j-1).Coprime 3 := by
  have hm := two_pow_odd_mod_three j hj
  have hp : 0<2^j := pow_pos (by decide) _
  apply Nat.Coprime.symm
  apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
  intro hd
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

/-- The same unit-group argument now for this literal constructed
root field. No dependence on GaloisField's norm theorems. -/
theorem cube_bijective (j : ℕ) (hj : Odd j) (hj0 : j≠0) :
    Function.Bijective (fun x : RootField j => x^3) := by
  have hu : (Nat.card (RootField j)ˣ).Coprime 3 := by
    rw [Nat.card_units,rootField_card j hj0]
    exact odd_cube_coprime j hj
  have hp : Function.Bijective (fun x : (RootField j)ˣ => x^3) :=
    Nat.Coprime.pow_left_bijective hu
  apply Function.Injective.bijective_of_finite
  intro x y h
  by_cases hx : x=0
  · subst x
    have hy : y^3=0 := by simpa using h.symm
    exact (eq_zero_of_pow_eq_zero hy).symm
  by_cases hy : y=0
  · subst y
    have hx3 : x^3=0 := by
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using h
    exact (hx (eq_zero_of_pow_eq_zero hx3)).elim
  have he : (Units.mk0 x hx)^3=(Units.mk0 y hy)^3 := by
    apply Units.ext
    simpa using h
  exact congrArg Units.val (hp.1 he)

end DoubleCritical.PrivateCover.Narrow
