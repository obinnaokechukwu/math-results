module
public import Erdos1189.CutoffCountingModel
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Uniform factorial log comparison; the zero factorial is included. -/
theorem density_log_factorial (n:ℕ) :
    (n:ℝ)*Real.log n-n≤Real.log (n.factorial:ℝ) ∧
    Real.log (n.factorial:ℝ)≤(n:ℝ)*Real.log n-n+1+Real.log ((n:ℝ)+1) := by
  have hLow:=Real.le_sum_log_nat n
  rw [Real.sum_log_eq_log_factorial] at hLow
  refine ⟨hLow,?_⟩
  by_cases hn:n=0
  · subst n;simp
  · have hnR:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hUp:=Real.sum_log_le hnR
    rw [Nat.floor_natCast,Real.sum_log_eq_log_factorial] at hUp
    have hlog:=Real.log_le_log (show 0<(n:ℝ) by linarith) (show (n:ℝ)≤(n:ℝ)+1 by linarith)
    linarith

theorem density_entropy_identity (v u:ℕ) (hu:u≤v) :
    (v:ℝ)*binaryEntropy ((u:ℝ)/v) =
      (v:ℝ)*Real.log v-(u:ℝ)*Real.log u-((v-u:ℕ):ℝ)*Real.log (v-u:ℕ) := by
  by_cases h0:u=0
  · subst u;simp [binaryEntropy]
  by_cases he:u=v
  · subst u
    have hv : (v:ℝ)≠0:=by exact_mod_cast h0
    simp [binaryEntropy,hv]
  have hv:0<(v:ℝ):=by exact_mod_cast (show 0<v by omega)
  have hu0:0<(u:ℝ):=by exact_mod_cast (show 0<u by omega)
  have hd:0<((v-u:ℕ):ℝ):=by exact_mod_cast (show 0<v-u by omega)
  have hEq:1-(u:ℝ)/v=((v-u:ℕ):ℝ)/v:=by
    rw [Nat.cast_sub hu]
    field_simp
  unfold binaryEntropy
  rw [hEq,Real.log_div hu0.ne' hv.ne',Real.log_div hd.ne' hv.ne']
  push_cast [Nat.cast_sub hu]
  field_simp
  ring

theorem density_log_choose_identity (v u:ℕ) (hu:u≤v) :
    Real.log (v.choose u:ℝ)=Real.log (v.factorial:ℝ)-Real.log (u.factorial:ℝ)-
      Real.log ((v-u).factorial:ℝ) := by
  have h : (v.choose u:ℝ)*(u.factorial:ℝ)*((v-u).factorial:ℝ)=v.factorial:=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu
  have hC:0<(v.choose u:ℝ):=by exact_mod_cast Nat.choose_pos hu
  have hU:0<(u.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos u
  have hD:0<((v-u).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (v-u)
  have hh:=congrArg Real.log h
  rw [Real.log_mul (mul_ne_zero hC.ne' hU.ne') hD.ne',Real.log_mul hC.ne' hU.ne'] at hh
  linarith

/-- True binomial entropy bound, uniform even for u=0,v. Its loss
is at most 2+2 log(v+1), no fixed-density assumption per tuple. -/
theorem density_log_choose_bounds (v u:ℕ) (hu:u≤v) :
    (v:ℝ)*binaryEntropy ((u:ℝ)/v)-2*(1+Real.log ((v:ℝ)+1))≤Real.log (v.choose u:ℝ) ∧
    Real.log (v.choose u:ℝ)≤(v:ℝ)*binaryEntropy ((u:ℝ)/v)+1+Real.log ((v:ℝ)+1) := by
  have hV:=density_log_factorial v
  have hU:=density_log_factorial u
  have hD:=density_log_factorial (v-u)
  have hLU:Real.log ((u:ℝ)+1)≤Real.log ((v:ℝ)+1):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hu 1)
  have hLD:Real.log (((v-u:ℕ):ℝ)+1)≤Real.log ((v:ℝ)+1):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le v u) 1)
  rw [density_entropy_identity v u hu,density_log_choose_identity v u hu]
  have hCast:((v-u:ℕ):ℝ)=(v:ℝ)-u:=Nat.cast_sub hu
  constructor <;> linarith [hV.1,hV.2,hU.1,hU.2,hD.1,hD.2,hCast]

end Erdos1189
