module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace TuranConvex

/-- Finite Taylor-family coefficients with bounded values and bounded
normal gaps give a uniform body sandwich and strict total gap. The
exponents are positive and the estimates are valid for signed s. -/
public theorem finite_support_normal_gap_sum
    (m : ℕ) (B C : Fin m→ℝ)
    (hB : ∀ j,0≤B j) (hC : ∀ j,0≤C j) :
    ∃ δ>0,∀ s:ℝ,|s|<δ→∀ (p e:Fin m→ℝ) (a:ℝ),
      (∀ j,|p j|≤B j)→0≤a→(∀ j,|e j|≤C j*a)→
      (1/2≤1+∑ j:Fin m,s^(j.val+1)*p j ∧
        1+∑ j:Fin m,s^(j.val+1)*p j≤2) ∧
      (1/2)*a≤a+∑ j:Fin m,s^(j.val+1)*e j := by
  let T : ℝ := (∑ j,B j)+(∑ j,C j)+1
  have hT : 0<T := by
    dsimp [T]
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _=>hB j),Finset.sum_nonneg (s:=Finset.univ) (fun j _=>hC j)]
  refine ⟨min 1 ((1/2)/T),lt_min zero_lt_one (div_pos (by norm_num) hT),?_⟩
  intro s hs p e a hp ha he
  have hs₁ : |s|≤1 := (lt_of_lt_of_le hs (min_le_left ..)).le
  have hsT : |s| *T≤1/2 := ((le_div_iff₀ hT).mp
    (lt_of_lt_of_le hs (min_le_right ..)).le)
  have hpow (j:Fin m) : |s^(j.val+1)|≤|s| := by
    rw [abs_pow,pow_succ]
    calc
      |s| ^j.val*|s|≤1*|s| := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg s) hs₁) (abs_nonneg s)
      _=|s|:=one_mul _
  have hBP : ∑ j,B j≤T := by
    dsimp [T]
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _=>hC j)]
  have hCP : ∑ j,C j≤T := by
    dsimp [T]
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _=>hB j)]
  have hP : |∑ j:Fin m,s^(j.val+1)*p j|≤1/2 := by
    calc
      |∑ j:Fin m,s^(j.val+1)*p j|≤∑ j:Fin m,|s^(j.val+1)*p j| := Finset.abs_sum_le_sum_abs ..
      _≤∑ j:Fin m,|s| *B j := Finset.sum_le_sum fun j _=>by
        rw [abs_mul]
        exact mul_le_mul (hpow j) (hp j) (abs_nonneg _) (abs_nonneg _)
      _=|s| *(∑ j,B j) := (Finset.mul_sum ..).symm
      _≤|s| *T := mul_le_mul_of_nonneg_left hBP (abs_nonneg s)
      _≤1/2 := hsT
  have hE : |∑ j:Fin m,s^(j.val+1)*e j|≤(1/2)*a := by
    calc
      |∑ j:Fin m,s^(j.val+1)*e j|≤∑ j:Fin m,|s^(j.val+1)*e j| := Finset.abs_sum_le_sum_abs ..
      _≤∑ j:Fin m,|s| *(C j*a) := Finset.sum_le_sum fun j _=>by
        rw [abs_mul]
        exact mul_le_mul (hpow j) (he j) (abs_nonneg _) (abs_nonneg _)
      _=(|s| *(∑ j,C j))*a := by
        simp only [← mul_assoc,Finset.sum_mul,Finset.mul_sum]
      _≤(|s| *T)*a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCP (abs_nonneg s)) ha
      _≤(1/2)*a := mul_le_mul_of_nonneg_right hsT ha
  have hp' := abs_le.mp hP
  have he' := abs_le.mp hE
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

end TuranConvex
