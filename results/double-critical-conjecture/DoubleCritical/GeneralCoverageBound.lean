module

public import DoubleCritical.GeneralErrorBounds
public import DoubleCritical.AppendixAConstants
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Real coverage probability (12) for the general fixed data.
Polynomial bounds give P, MP≤2^(d/8). The two list/count factors have
logarithmic upper bounds 30pd and pd; the negative tail is exactly
2000p−3p(4096d)/200. For d≥128 their sum is ≤−16. This proves the
needed strict 1/16 bound without summing or evaluating huge powers. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth
open ExplicitConstants

private theorem general_two_pow_le_exp (a : ℕ) : (2:ℝ)^a ≤ Real.exp (a:ℝ) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    calc
      (2:ℝ) = 1+1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
  calc
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) h2 a
    _ = _ := by rw [← Real.exp_natCast_mul]; simp

theorem general_s_plus_one_upper (d : ℕ) :
    sGeneral d+1≤2^(2*d+5) := by
  have hp := s_general_upper d
  have hpos : 1≤(2:ℕ)^(2*d+4) := Nat.pow_pos (by decide)
  calc
    _ ≤ (2^(2*d+4))*2 := by omega
    _ = (2:ℕ)^((2*d+4)+1) := (pow_succ (2:ℕ) (2*d+4)).symm
    _ = _ := congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)

theorem general_MP_log_bound (d : ℕ) (hd : 8≤d)
    (hMP : MGeneral d*PGeneral d≤2^(d/8)) :
    (MGeneral d*PGeneral d)*(2*d+5)≤pGeneral d*d := by
  have hD : 2*d+5≤4*d := by omega
  have hp : 2^(d-1)≤pGeneral d := Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 2^(d/8)*(4*d) := Nat.mul_le_mul hMP hD
    _ = 2^(d/8+2)*d := by rw [pow_add]; ring
    _ ≤ 2^(d-1)*d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem general_coverage_bound12 (d : ℕ) (hd : 128≤d)
    (hP : PGeneral d≤2^(d/8)) (hMP : MGeneral d*PGeneral d≤2^(d/8)) :
    ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d) *
      ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d) *
      Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200) < (1:ℝ)/16 := by
  have hA : ((1+sGeneral d*PGeneral d:ℕ):ℝ)≤Real.exp ((3*d:ℕ):ℝ) := by
    calc
      _ ≤ (2:ℝ)^(2*d+d/8+5) := by exact_mod_cast general_list_base_upper d hP
      _ ≤ (2:ℝ)^(3*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := general_two_pow_le_exp _
  have hB : ((sGeneral d+1:ℕ):ℝ)≤Real.exp ((2*d+5:ℕ):ℝ) := by
    exact (show ((sGeneral d+1:ℕ):ℝ)≤(2:ℝ)^(2*d+5) by exact_mod_cast general_s_plus_one_upper d).trans (general_two_pow_le_exp _)
  have hAp : ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)≤
      Real.exp (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ)) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA _).trans_eq (Real.exp_natCast_mul _ _).symm
  have hBp : ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)≤
      Real.exp (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ)) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB _).trans_eq (Real.exp_natCast_mul _ _).symm
  have hlog : (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))≤(pGeneral d:ℝ)*(d:ℝ) := by
    exact_mod_cast general_MP_log_bound d (by omega) hMP
  have hp : (1:ℝ)≤(pGeneral d:ℝ) := by exact_mod_cast (Nat.pow_pos (by decide : 0<3) : 1≤pGeneral d)
  have hd' : (128:ℝ)≤d := by exact_mod_cast hd
  have hdP : (128:ℝ)*(pGeneral d:ℝ)≤(d:ℝ)*(pGeneral d:ℝ) :=
    mul_le_mul_of_nonneg_right hd' (by linarith)
  let E : ℝ := 2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200
  calc
    _ ≤ Real.exp (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))*
          Real.exp (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))*Real.exp E :=
      mul_le_mul_of_nonneg_right (mul_le_mul hAp hBp (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))+
          (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))+E) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by
      calc
        _ ≤ (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ)) + (pGeneral d:ℝ)*(d:ℝ) + E :=
          add_le_add (add_le_add (le_refl (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))) hlog) (le_refl E)
        _ ≤ -16 := by
          dsimp [E]
          unfold MGeneral
          push_cast
          nlinarith only [hdP,hp])
    _ < (1:ℝ)/16 := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (16:ℝ)]

end DoubleCritical.ExplicitGrowth
