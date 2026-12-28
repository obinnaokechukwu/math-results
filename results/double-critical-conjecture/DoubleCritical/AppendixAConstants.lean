module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! Appendix A: exact unmarked numerical instance d=96,h=3.
All closed comparisons use kernel-decidable natural arithmetic; no
native_decide, graph enumeration, assumed probability statement, or
new axiom. The finite counting lemmas must still establish that the
five bad-event probabilities obey the manuscript bounds. -/
@[expose] public section
namespace DoubleCritical.ExplicitConstants

open scoped BigOperators

def p96 : ℕ := 3^95
def s96 : ℕ := 9*p96
def t96 : ℕ := 10*p96
def f96 : ℕ := 579
def q96 : ℕ := 480
def D96 : ℕ := 2^21
def M96 : ℕ := 393216
def m96 : ℕ := 2*D96^2*M96
def P96 : ℕ := f96*m96
def n96 : ℕ := 3*p96*m96
def R96 : ℕ := 2^90
def w96 : ℕ := 2^10
def k96 : ℕ := w96*R96*t96+1

theorem appendixA_scale :
    2^150 < p96 ∧ p96 < 2^151 ∧ s96 < 2^155 ∧ t96 < 2^155 ∧
    m96 < 2^62 ∧ P96 < 2^72 ∧ n96 < 2^215 := by decide

theorem appendixA_side_conditions :
    p96/3 < p96-3 ∧ q96-3>200 ∧ 2*3<10*p96 ∧
    2*P96<3*p96 ∧ n96≥4*t96 := by decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Cross-multiplied form of the bound (9), strictly below 1/16. -/
theorem appendixA_bound9_num :
    16*P96*s96*(1+q96)*2 < 2^q96 := by decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- Cross-multiplied form of the bound (10), strictly below 1/16. -/
theorem appendixA_bound10_num :
    16*n96*s96*P96*(m96*P96)^32 < (2*p96)^32 := by
  have hb : 16*n96*s96*P96 < 2^(17*32) := by decide
  have hratio : 2^17*(m96*P96) ≤ 2*p96 := by decide
  have hpos : 0<(m96*P96)^32 := Nat.pow_pos (by decide)
  calc
    _ < 2^(17*32)*(m96*P96)^32 := Nat.mul_lt_mul_of_pos_right hb hpos
    _ = (2^17*(m96*P96))^32 :=
      (congrArg (fun z : ℕ => z*(m96*P96)^32) (pow_mul (2:ℕ) 17 32)).trans
        (mul_pow (2^17 : ℕ) (m96*P96) 32).symm
    _ ≤ _ := Nat.pow_le_pow_left hratio 32

set_option exponentiation.threshold 640 in
/-- Cross-multiplied form of the bound (11), strictly below 1/16.
Only moderate-length integer powers occur, never a graph-size exponent. -/
theorem appendixA_bound11_num :
    16*n96^200*(200*P96)^640 < (2*p96)^640 := by
  obtain ⟨_,_,_,_,_,_,hn0⟩ := appendixA_scale
  have hn : n96≤2^215 := hn0.le
  have hbase : 1 < (2 : ℕ) := by decide
  have hexponents : 4+215*200 < 71*640 := by decide
  have hmono : ∀ m n : ℕ, m < n → (2 : ℕ)^m < 2^n :=
    fun _ _ h => Nat.pow_lt_pow_right hbase h
  have hbound : 16*n96^200 < 2^(71*640) := by
    calc
      _ ≤ 16*(2^215 : ℕ)^200 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn 200)
      _ = 2^(4+215*200) := by rw [show (16:ℕ)=2^4 by decide, pow_add,pow_mul]
      _ < 2^(71*640) := hmono (4+215*200) (71*640) hexponents
  have hratio : 2^71*(200*P96)≤2*p96 := by decide
  have hpos : 0<(200*P96)^640 := Nat.pow_pos (by decide)
  calc
    _ < 2^(71*640)*(200*P96)^640 := Nat.mul_lt_mul_of_pos_right hbound hpos
    _ = (2^71*(200*P96))^640 :=
      (congrArg (fun z : ℕ => z*(200*P96)^640) (pow_mul (2:ℕ) 71 640)).trans
        (mul_pow (2^71 : ℕ) (200*P96) 640).symm
    _ ≤ _ := Nat.pow_le_pow_left hratio 640

def bracket13Num : ℕ := s96*(1+s96*P96)*2^q96
def bracket13Den : ℕ := 12^(q96-200-3)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- The infinite geometric upper estimate dominates the desired finite
sum in (13); this is its exact rational cross-multiplication. -/
theorem appendixA_bound13_num :
    bracket13Num < bracket13Den ∧
    16*P96*bracket13Num < bracket13Den-bracket13Num := by decide

/-- Integer side estimates used for the analytic coverage bound (12). -/
theorem appendixA_coverage_num :
    1+s96*P96 < 2^228 ∧ s96+1 < 2^156 ∧
    M96*P96*156 < p96 ∧ 5800*200*p96 < 3*p96*M96 := by decide

private theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  calc
    (2:ℝ) = 1+1 := by norm_num
    _ ≤ Real.exp 1 := Real.add_one_le_exp 1

private theorem two_pow_le_exp (a : ℕ) : (2:ℝ)^a ≤ Real.exp (a:ℝ) := by
  calc
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) two_le_exp_one a
    _ = _ := by rw [← Real.exp_natCast_mul]; simp

/-- Formula (12), with casts of the finite cardinalities and the exact
same exponents as the manuscript. The proof uses exp bounds, not a
computation of powers with graph-sized exponents. -/
theorem appendixA_bound12_real :
    ((1+s96*P96 : ℕ):ℝ)^(10*p96) * ((s96+1 : ℕ):ℝ)^(M96*P96) *
      Real.exp (2000*(p96:ℝ) - 3*(p96:ℝ)*(M96:ℝ)/200) < (1:ℝ)/16 := by
  obtain ⟨h1,h2,h3,h4⟩ := appendixA_coverage_num
  have hA : ((1+s96*P96 : ℕ):ℝ) ≤ Real.exp 228 := by
    calc
      _ ≤ (2:ℝ)^228 := by exact_mod_cast h1.le
      _ ≤ _ := two_pow_le_exp 228
  have hB : ((s96+1 : ℕ):ℝ) ≤ Real.exp 156 := by
    calc
      _ ≤ (2:ℝ)^156 := by exact_mod_cast h2.le
      _ ≤ _ := two_pow_le_exp 156
  have hA0 : 0 ≤ ((1+s96*P96 : ℕ):ℝ) := Nat.cast_nonneg _
  have hB0 : 0 ≤ ((s96+1 : ℕ):ℝ) := Nat.cast_nonneg _
  have hAp :
      ((1+s96*P96 : ℕ):ℝ)^(10*p96) ≤ Real.exp (((10*p96 : ℕ):ℝ)*228) := by
    calc
      _ ≤ (Real.exp 228)^(10*p96) := pow_le_pow_left₀ hA0 hA _
      _ = _ := (Real.exp_natCast_mul (10*p96) 228).symm
  have hBp :
      ((s96+1 : ℕ):ℝ)^(M96*P96) ≤ Real.exp (((M96*P96 : ℕ):ℝ)*156) := by
    calc
      _ ≤ (Real.exp 156)^(M96*P96) := pow_le_pow_left₀ hB0 hB _
      _ = _ := (Real.exp_natCast_mul (M96*P96) 156).symm
  have h3r : (((M96*P96 : ℕ):ℝ)*156) < (p96:ℝ) := by exact_mod_cast h3
  have h4r0 : (5800:ℝ)*200*(p96:ℝ) < 3*(p96:ℝ)*(M96:ℝ) := by exact_mod_cast h4
  have h4r : 5800*(p96:ℝ)<3*(p96:ℝ)*(M96:ℝ)/200 := by linarith
  have hp : (1:ℝ)≤(p96:ℝ) := by
    exact_mod_cast (show (1:ℕ)≤p96 by decide)
  let E : ℝ := 2000*(p96:ℝ)-3*(p96:ℝ)*(M96:ℝ)/200
  calc
    _ ≤ Real.exp (((10*p96 : ℕ):ℝ)*228) *
          Real.exp (((M96*P96 : ℕ):ℝ)*156) * Real.exp E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hAp hBp (pow_nonneg hB0 _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((((10*p96 : ℕ):ℝ)*228) + (((M96*P96 : ℕ):ℝ)*156) + E) := by
      rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by
      dsimp [E]
      push_cast at h3r ⊢
      linarith only [h3r,h4r,hp])
    _ < (1:ℝ)/16 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (16:ℝ)]

/-- §6.6 finite sum bound, obtained by the exact finite geometric identity.
This separates the combinatorial event estimate from the numerical
ratio, and never evaluates a sum through the enormous parameter p/4. -/
theorem finite_positive_geom_bound (x : ℝ) (hx : 0≤x) (h1 : x<1) (K : ℕ) :
    (∑ u ∈ Finset.range K, x^(u+1)) ≤ x/(1-x) := by
  have hpos : 0<(1-x) := by linarith
  have hm : (∑ u ∈ Finset.range K, x^u)*(1-x)=1-x^K := geom_sum_mul_neg x K
  apply (le_div_iff₀ hpos).2
  have he : (∑ u ∈ Finset.range K, x^(u+1)) =
      (∑ u ∈ Finset.range K, x^u)*x := by
    simp_rw [pow_succ]
    rw [Finset.sum_mul]
  rw [he,mul_right_comm,hm]
  have hnon : 0≤x^K := pow_nonneg hx _
  have hp := mul_nonneg hnon hx
  nlinarith

theorem appendixA_bound13_real (K : ℕ) :
    (P96:ℝ) * (∑ u ∈ Finset.range K,
      ((bracket13Num:ℝ)/(bracket13Den:ℝ))^(u+1)) < (1:ℝ)/16 := by
  let x : ℝ := (bracket13Num:ℝ)/(bracket13Den:ℝ)
  have hden : (0:ℝ)<(bracket13Den:ℝ) := by
    exact Nat.cast_pos.mpr (show (0:ℕ)<bracket13Den from Nat.pow_pos (by decide : 0 < 12))
  have hx : 0≤x := div_nonneg (Nat.cast_nonneg _) hden.le
  have hnum : (bracket13Num:ℝ)<(bracket13Den:ℝ) := by
    exact_mod_cast appendixA_bound13_num.1
  have h1 : x<1 := by
    apply (div_lt_iff₀ hden).2
    simpa only [one_mul] using hnum
  have hratio0 : (16:ℝ)*(P96:ℝ)*(bracket13Num:ℝ) <
      (bracket13Den:ℝ)-(bracket13Num:ℝ) := by
    have hh : ((16*P96*bracket13Num : ℕ):ℝ) <
        ((bracket13Den-bracket13Num : ℕ):ℝ) := by
      exact_mod_cast appendixA_bound13_num.2
    push_cast [Nat.cast_sub appendixA_bound13_num.1.le] at hh
    exact hh
  have hratio : (P96:ℝ)*(x/(1-x)) < (1:ℝ)/16 := by
    dsimp [x]
    have hd : (0:ℝ) < (bracket13Den:ℝ)-(bracket13Num:ℝ) := sub_pos.mpr hnum
    have he : 1-(bracket13Num:ℝ)/(bracket13Den:ℝ) =
        ((bracket13Den:ℝ)-(bracket13Num:ℝ))/(bracket13Den:ℝ) := by
      field_simp [hden.ne']
    rw [he,div_div_div_cancel_right₀ hden.ne']
    rw [←mul_div_assoc]
    apply (div_lt_div_iff₀ hd (by norm_num : (0:ℝ)<16)).2
    nlinarith
  exact (mul_le_mul_of_nonneg_left (finite_positive_geom_bound x hx h1 K)
    (Nat.cast_nonneg P96)).trans_lt hratio

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
/-- The final unmarked choices of §7, Appendix A. These only certify the
number inequalities; Proposition 4.1 and Lemma 2.2 still must be proved. -/
theorem appendixA_extension_sizes :
    n96+3<2^216 ∧ 4*P96+12+3<2^75 ∧
      12*(2^216)*(2^75)<2^300 ∧
      1+96*300*2^75<R96 ∧ R96*n96<2^305 ∧
      2^1023>2^11*(2^610+8) := by decide

/-- The actual Proposition 4.1 budget follows from the *proved* least odd
power upper bound, not from an unverified exponent assumption. -/
theorem appendixA_bit_budget (s0 b j : ℕ)
    (hs : s0≤n96+3) (hb : b≤4*P96+12)
    (hpow : 2^j<12*s0*(b+3)) :
    j<300 ∧ 1+96*b*j<R96 := by
  obtain ⟨hS,hB,hQ,hR,_,_⟩ := appendixA_extension_sizes
  have hs' : s0≤2^216 := hs.trans hS.le
  have hb' : b+3≤2^75 := by omega
  have hprod : 12*s0*(b+3)≤12*(2^216)*(2^75) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 12 hs') hb'
  have he : 2^j<2^300 := hpow.trans_le (hprod.trans hQ.le)
  have hbase : 1 < (2 : ℕ) := by decide
  have hreflect : ∀ a b : ℕ, (2 : ℕ)^a < 2^b → a < b :=
    fun a b h => (Nat.pow_lt_pow_iff_right (a:=2) (n:=a) (m:=b) hbase).1 h
  have hj : j<300 := hreflect j 300 he
  have hbudget : 96*b*j≤96*2^75*300 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 96 (by omega : b≤2^75)) hj.le
  have heq : 96*2^75*300=96*300*2^75 := by ac_rfl
  rw [heq] at hbudget
  exact ⟨hj,lt_of_le_of_lt (by omega : 1+96*b*j≤1+96*300*2^75) hR⟩

/-- The exact inequality (3) for any target list no larger than the
conservative all-pairs bound plus eight further targets in Appendix A. -/
theorem appendixA_line_budget (targets : ℕ)
    (h : targets≤(R96*n96)^2+8) :
    2*w96*targets<2^(w96-1) := by
  obtain ⟨_,_,_,_,hN,hline⟩ := appendixA_extension_sizes
  have hh : (R96*n96)^2≤2^610 := by
    calc
      _ ≤ (2^305 : ℕ)^2 := Nat.pow_le_pow_left hN.le 2
      _ = 2^(305*2) := (pow_mul (2:ℕ) 305 2).symm
      _ = 2^610 := congrArg (fun n : ℕ => (2:ℕ)^n) (by decide : 305*2=610)
  have ht : targets≤2^610+8 := h.trans (Nat.add_le_add_right hh 8)
  have ht' : 2*w96*targets≤2^11*(2^610+8) := by
    have e : 2*w96=2^11 := by decide
    rw [e]
    exact Nat.mul_le_mul_left _ ht
  have e : w96-1=1023 := by decide
  rw [e]
  exact ht'.trans_lt hline

theorem exact_k_star : k96=10*2^100*3^95+1 ∧ k96<2^254 := by decide

end DoubleCritical.ExplicitConstants
