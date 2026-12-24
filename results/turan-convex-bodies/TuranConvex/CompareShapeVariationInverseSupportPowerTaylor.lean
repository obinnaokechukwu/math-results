module
public import TuranConvex.CompareShapeVariationDimensionPowerTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace TuranConvex

/-- The literal inverse-support power in the C¹ path variation lemma. -/
theorem compareShapeVariation_inverseSupportPowerTaylor (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 / 2 →
      |((1 + u)^d)⁻¹ - (1 - (d:ℝ)*u + ((d:ℝ)*((d:ℝ)+1)/2)*u^2)| ≤
        C * |u|^3 := by
  obtain ⟨K, hK, hTaylor⟩ := compareShapeVariation_dimensionPowerTaylor d
  let n : ℝ := d
  let A : ℝ := n * (n - 1) / 2
  let B : ℝ := n * (n + 1) / 2
  let M : ℝ := 1 + |n| + |B|
  let N : ℝ := |n * (B - A)| + |A * B| + M * K
  let L : ℝ := (1 / 2 : ℝ)^d
  have hL : 0 < L := pow_pos (by norm_num) _
  have hM : 0 ≤ M :=
    add_nonneg (add_nonneg (by norm_num) (abs_nonneg n)) (abs_nonneg B)
  have hN : 0 ≤ N := by
    dsimp only [N]
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hM hK)
  refine ⟨N / L, div_nonneg hN hL.le, ?_⟩
  intro u hu
  let D : ℝ := (1 + u)^d
  let P : ℝ := 1 - n*u + B*u^2
  let Q : ℝ := 1 + n*u + A*u^2
  have hx : |u| ≤ 1 := by linarith only [hu]
  have hbase : (1 / 2 : ℝ) ≤ 1 + u := by linarith only [(abs_le.mp hu).1]
  have hLD : L ≤ D := pow_le_pow_left₀ (by norm_num) hbase d
  have hD : 0 < D := hL.trans_le hLD
  have hR : |D - Q| ≤ K * |u|^3 := hTaylor u hx
  have hx2 : |u|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hP : |P| ≤ M := by
    change |1 - n*u + B*u^2| ≤ M
    calc
      _ ≤ |1 - n*u| + |B*u^2| := abs_add_le _ _
      _ ≤ (1 + |n| * |u|) + |B| * |u|^2 := by
        have hfirst : |1 - n*u| ≤ 1 + |n| * |u| := by
          simpa only [sub_eq_add_neg, abs_neg, abs_one, abs_mul] using
            (abs_add_le (1 : ℝ) (-(n*u)))
        rw [abs_mul B, abs_pow]
        exact add_le_add hfirst (le_refl _)
      _ ≤ M := by
        have hn := mul_le_mul_of_nonneg_left hx (abs_nonneg n)
        have hb := mul_le_mul_of_nonneg_left hx2 (abs_nonneg B)
        dsimp only [M]
        simpa only [mul_one] using add_le_add (add_le_add (le_refl (1 : ℝ)) hn) hb
  have hcancel : P * D - 1 = n*(B-A)*u^3 + (A*B)*u^4 + P*(D-Q) := by
    dsimp only [P,Q,A,B]
    ring
  have h4 : |u|^4 ≤ |u|^3 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg u) 3)
  have hnum : |1 - P * D| ≤ N * |u|^3 := by
    rw [abs_sub_comm, hcancel]
    calc
      _ ≤ |n*(B-A)*u^3 + (A*B)*u^4| + |P*(D-Q)| := abs_add_le _ _
      _ ≤ (|n*(B-A)*u^3| + |(A*B)*u^4|) + |P*(D-Q)| :=
        add_le_add (abs_add_le (n*(B-A)*u^3) ((A*B)*u^4))
          (le_refl |P*(D-Q)|)
      _ = (|n*(B-A)| * |u|^3 + |A*B| * |u|^4) + |P| * |D-Q| := by
        rw [abs_mul (n*(B-A)) (u^3), abs_mul (A*B) (u^4),
          abs_pow u 3, abs_pow u 4, abs_mul P (D-Q)]
      _ ≤ (|n*(B-A)| * |u|^3 + |A*B| * |u|^3) + M*(K*|u|^3) :=
        add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))
          (mul_le_mul hP hR (abs_nonneg _) hM)
      _ = _ := by dsimp only [N]; ring
  have heq : D⁻¹ - P = (1 - P*D) / D := by
    apply (eq_div_iff hD.ne').2
    rw [sub_mul, inv_mul_cancel₀ hD.ne']
  change |D⁻¹ - P| ≤ (N / L) * |u|^3
  rw [heq, abs_div, abs_of_nonneg hD.le]
  calc
    _ ≤ (N * |u|^3) / D := div_le_div_of_nonneg_right hnum hD.le
    _ ≤ (N * |u|^3) / L :=
      div_le_div_of_nonneg_left (mul_nonneg hN (pow_nonneg (abs_nonneg _) _)) hL hLD
    _ = _ := by ring

end TuranConvex
