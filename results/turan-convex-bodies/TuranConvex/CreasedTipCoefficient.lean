module

public import TuranConvex.CreasedTipGraphs
import all TuranConvex.CreasedTipGraphs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5: finite sum of the physical signed-orthant coefficients -/

public section

open scoped BigOperators ContDiff

namespace TuranConvex

/-- The actual reciprocal horizontal corner factor of one signed graph.
It contains no vertical multiplier and is not itself an integral. -/
noncomputable def creaseUpperTipOrthantReciprocal {d : ℕ} {v : Fin d}
    (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (i : Fin 3) (σ : CreaseSignPattern v) : ℂ :=
  ∏ j : CreaseHorizontalIndex v,
    (↑((fderiv ℝ (g i σ) 0) (EuclideanSpace.single j (1 : ℝ))) : ℂ)⁻¹

/-- The actual coefficient of one upper tip only. The explicit minus sign
is from the upper vertical endpoint, not from a horizontal orthant. -/
noncomputable def creaseUpperTipCoefficient {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (zUpper : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  (-(Complex.I ^ d)⁻¹) * ∏ j : CreaseHorizontalIndex v,
    ((↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j true) : ℂ)⁻¹ -
      (↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j false) : ℂ)⁻¹)

/-- Every actual signed horizontal derivative is nonzero at the graph vertex. -/
theorem creaseUpperTipGraphDeriv_ne_zero {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g)
    (i : Fin 3) (σ : CreaseSignPattern v) (j : CreaseHorizontalIndex v) :
    (fderiv ℝ (g i σ) 0) (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
  have hRaw (s : Bool) : creaseUpperTipGraphSlope Φ b v h κ a zUpper i j s ≠ 0 := by
    obtain ⟨hneg,hpos,_⟩ :=
      creaseUpperTipGraphSlope_ne Φ b v h κ a K zLower zUpper hs i j
    cases s
    · exact hneg
    · exact hpos
  have hSign (s : Bool) : creaseOrthantSign s ≠ 0 := by
    cases s <;> norm_num [creaseOrthantSign]
  rw [hg.signed_jet i σ j]
  exact mul_ne_zero (hSign (σ j)) (hRaw (σ j))

/-- Summing the literal signed-graph reciprocal factors gives a product
of positive-side minus negative-side reciprocals in Cartesian coordinates. -/
theorem creaseUpperTip_reciprocal_sum {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zUpper : Fin 3 → ℝ)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g) (i : Fin 3) :
    (∑ σ : CreaseSignPattern v, creaseUpperTipOrthantReciprocal g i σ) =
      ∏ j : CreaseHorizontalIndex v,
        ((↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j true) : ℂ)⁻¹ -
          (↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j false) : ℂ)⁻¹) := by
  classical
  let T (j : CreaseHorizontalIndex v) (s : Bool) : ℂ :=
    (↑(creaseOrthantSign s * creaseUpperTipGraphSlope Φ b v h κ a zUpper i j s) : ℂ)⁻¹
  calc
    (∑ σ : CreaseSignPattern v, creaseUpperTipOrthantReciprocal g i σ) =
        ∑ σ : CreaseSignPattern v, ∏ j : CreaseHorizontalIndex v, T j (σ j) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      unfold creaseUpperTipOrthantReciprocal
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hg.signed_jet i σ j]
    _ = ∏ j : CreaseHorizontalIndex v, ∑ s : Bool, T j s := (Fintype.prod_sum T).symm
    _ = ∏ j : CreaseHorizontalIndex v,
        ((↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j true) : ℂ)⁻¹ -
          (↑(creaseUpperTipGraphSlope Φ b v h κ a zUpper i j false) : ℂ)⁻¹) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [T,creaseOrthantSign,sub_eq_add_neg]

/-- Distinct actual raw one-sided slopes suffice for nonvanishing;
opposite signs are not required at a shoulder. -/
theorem creaseUpperTipCoefficient_ne_zero {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zLower zUpper : Fin 3 → ℝ)
    (hs : CreasedSixTipSections Φ b v h κ a K zLower zUpper) (i : Fin 3) :
    creaseUpperTipCoefficient Φ b v h κ a zUpper i ≠ 0 := by
  unfold creaseUpperTipCoefficient
  refine mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero d Complex.I_ne_zero))) ?_
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply sub_ne_zero.mpr
  intro hInv
  have hSlope := (creaseUpperTipGraphSlope_ne Φ b v h κ a K zLower zUpper hs i j).2.2
  exact hSlope (Complex.ofReal_injective (inv_injective hInv)).symm

/-- The finite algebra with the actual (negative) upper vertical factor
and the actual horizontal dimension. No endpoint estimate is implied. -/
theorem creaseUpperTip_scaled_orthant_sum {d : ℕ} (Φ : Ambient d → ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (Ambient d)) (v h : Fin d) (κ a : ℝ)
    (K : SymmetricBody d) (zUpper : Fin 3 → ℝ)
    (r δ : ℝ) (g : Fin 3 → CreaseSignPattern v → CreaseHorizontal v → ℝ)
    (hg : CreasedUpperTipGraphs Φ b v h κ a K zUpper r δ g) (i : Fin 3)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    let L := Complex.I * (Λ : ℂ)
    let m := Fintype.card (CreaseHorizontalIndex v)
    (-(L⁻¹)) * ((L ^ m)⁻¹) *
        (∑ σ : CreaseSignPattern v, creaseUpperTipOrthantReciprocal g i σ) =
      (((Λ : ℂ) ^ d)⁻¹) * creaseUpperTipCoefficient Φ b v h κ a zUpper i := by
  let L := Complex.I * (Λ : ℂ)
  let m := Fintype.card (CreaseHorizontalIndex v)
  have hCard : m + 1 = d := by
    change Fintype.card {j : Fin d // ¬j = v} + 1 = d
    rw [Fintype.card_subtype_compl (fun j : Fin d ↦ j = v), Fintype.card_subtype_eq,
      Fintype.card_fin]
    exact Nat.sub_add_cancel (by have hv := v.isLt; omega)
  have hL : L ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΛ.ne')
  have hMerge : (-(L⁻¹)) * ((L ^ m)⁻¹) = -((L ^ d)⁻¹) := by
    rw [← hCard]
    have hneg : -((L ^ (m + 1))⁻¹) = (-1 : ℂ) / (L ^ (m + 1)) := by
      rw [div_eq_mul_inv,neg_one_mul]
    rw [hneg]
    apply (eq_div_iff (pow_ne_zero _ hL)).2
    rw [pow_succ]
    calc
      (-(L⁻¹)) * ((L ^ m)⁻¹) * (L ^ m * L) =
          -((L⁻¹ * L) * ((L ^ m)⁻¹ * L ^ m)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hL, inv_mul_cancel₀ (pow_ne_zero m hL), one_mul]
  change (-(L⁻¹)) * ((L ^ m)⁻¹) *
        (∑ σ : CreaseSignPattern v, creaseUpperTipOrthantReciprocal g i σ) =
      (((Λ : ℂ) ^ d)⁻¹) * creaseUpperTipCoefficient Φ b v h κ a zUpper i
  rw [creaseUpperTip_reciprocal_sum Φ b v h κ a K zUpper r δ g hg i, hMerge]
  unfold creaseUpperTipCoefficient
  simp only [L,mul_pow,mul_inv_rev]
  ring

end TuranConvex
