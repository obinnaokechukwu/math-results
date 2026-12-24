module

public import TuranConvex.ManuscriptActualFourfoldOvalPolynomialBody
public import TuranConvex.ManuscriptActualPolynomialAllOrderGainAndCompetitiveDiscrepancy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped BigOperators

namespace TuranConvex

/-- The original fourfold oval has the actual support function
1+s cos(4θ), the exact area π(1−15s²/2), and for every order j
its true Turán excess on 2K is bounded by C_j |s|^j. The value
is the same manuscript complex Turán value, not an assumed bound
or a planar-star surrogate. -/
public theorem manuscript_actual_fourfold_oval_all_order_flatness (j : ℕ) :
    let E := EuclideanSpace ℝ (Fin 2)
    let S := sphere (0:E) 1
    let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => manuscriptFourfoldOvalPolynomial
    let K := fun s : ℝ => {x : E | ∀ θ : S, inner ℝ x θ.val≤
      1+∑ i : Fin 1, s^(i.val+1)*MvPolynomial.eval θ.val.ofLp (P i)}
    ∃ δ C : ℝ, 0<δ ∧ δ≤1/15 ∧ 0≤C ∧
      ∀ s : ℝ, |s|<δ →
        (volume : Measure E).real (K s)=Real.pi*(1-15*s^2/2) ∧
        0≤manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2) ∧
        manuscriptComplexTuranValue (K s)-Real.pi*(1-15*s^2/2)≤C*|s|^j := by
  classical
  intro E S P K
  have he : ∀ i (z : Fin 2 → ℝ),
      MvPolynomial.eval (fun a => -z a) (P i)=MvPolynomial.eval z (P i) :=
    (manuscript_actual_fourfold_oval_polynomial_body 0 (by norm_num)).1
  obtain ⟨δ,Cgain,_Cdist,hδ,hCg,_hCd,hAll⟩ :=
    manuscript_actual_polynomial_all_order_gain_and_competitive_discrepancy
      1 1 (j+1) (by norm_num) (Nat.succ_pos j) P he
  refine ⟨min δ (1/15),Real.pi*Cgain,lt_min hδ (by norm_num),
    min_le_right _ _,mul_nonneg Real.pi_pos.le hCg,?_⟩
  intro s hs
  have hsδ : |s|<δ := hs.trans_le (min_le_left _ _)
  have hs15 : |s|<1/15 := hs.trans_le (min_le_right _ _)
  have hArea : (volume : Measure E).real (K s)=Real.pi*(1-15*s^2/2) :=
    (manuscript_actual_fourfold_oval_polynomial_body s hs15).2.2
  have hsSq : s^2 < (1/15:ℝ)^2 := by
    have H := (sq_lt_sq₀ (abs_nonneg s) (by norm_num : (0:ℝ)≤1/15)).mpr hs15
    simpa only [sq_abs] using H
  have hVpos : 0<(volume : Measure E).real (K s) := by
    rw [hArea]
    exact mul_pos Real.pi_pos (by nlinarith only [hsSq])
  have hVle : (volume : Measure E).real (K s)≤Real.pi := by
    rw [hArea]
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg s] :
      1-15*s^2/2≤1) Real.pi_pos.le).trans_eq (mul_one _)
  let v := (volume : Measure E).real (K s)
  let T := manuscriptComplexTuranValue (K s)
  have hGain : 0≤T/v-1 ∧ T/v-1≤Cgain*|s|^(2*(j+1+1)) :=
    ⟨(hAll s hsδ).1,(hAll s hsδ).2.1⟩
  have hCancel : (T/v-1)*v=T-v := by
    rw [sub_mul,div_mul_cancel₀ _ hVpos.ne',one_mul]
  have hPow : |s|^(2*(j+1+1))≤|s|^j :=
    pow_le_pow_of_le_one (abs_nonneg s) (hs15.le.trans (by norm_num)) (by omega)
  have hBound : T-v≤Real.pi*Cgain*|s|^j := by
    calc
      T-v=(T/v-1)*v := hCancel.symm
      _ ≤ (Cgain*|s|^(2*(j+1+1)))*v :=
        mul_le_mul_of_nonneg_right hGain.2 hVpos.le
      _ ≤ (Cgain*|s|^j)*v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hCg) hVpos.le
      _ ≤ (Cgain*|s|^j)*Real.pi :=
        mul_le_mul_of_nonneg_left hVle (mul_nonneg hCg (pow_nonneg (abs_nonneg _) _))
      _ = Real.pi*Cgain*|s|^j := by ring
  have hZero : 0≤T-v := by
    rw [←hCancel]
    exact mul_nonneg hGain.1 hVpos.le
  refine ⟨hArea,?_⟩
  change 0≤T-Real.pi*(1-15*s^2/2) ∧ T-Real.pi*(1-15*s^2/2)≤Real.pi*Cgain*|s|^j
  have hv : v=Real.pi*(1-15*s^2/2) := hArea
  rw [←hv]
  exact ⟨hZero,hBound⟩

end TuranConvex
