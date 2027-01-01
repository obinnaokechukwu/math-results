module

public import DoubleCriticalV2.Probability.RootCoverageBound
public import DoubleCritical.CoverageActualNumeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Revised equation (11), with its literal two-factor sample and no
binomial conditioning multiplier. The numerical argument bounds powers
analytically, never evaluating a graph-sized exponent. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth

open ExplicitConstants

theorem root_two_pow_le_exp (a : ℕ) : (2:ℝ)^a ≤ Real.exp (a:ℝ) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1:ℝ)]
  calc
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) h2 a
    _ = _ := by rw [← Real.exp_natCast_mul]; simp

theorem root_coverage_numeric (p s P M ell : ℕ)
    (hbase : 1+s*P ≤ 2^ell)
    (htail : (10*(p:ℝ))*ell+2000*p-3*(p:ℝ)*M/200 ≤ -16) :
    ((1+s*P:ℕ):ℝ)^(10*p)*(2:ℝ)^(2000*p)*
      Real.exp (-(3*(p:ℝ))*M/200)<(1:ℝ)/16 := by
  have hA : ((1+s*P:ℕ):ℝ) ≤ Real.exp (ell:ℝ) :=
    (show ((1+s*P:ℕ):ℝ)≤(2:ℝ)^ell by exact_mod_cast hbase).trans
      (root_two_pow_le_exp ell)
  have hAp : ((1+s*P:ℕ):ℝ)^(10*p) ≤
      Real.exp (((10*p:ℕ):ℝ)*(ell:ℝ)) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hA _).trans_eq (Real.exp_natCast_mul _ _).symm
  have hBp := root_two_pow_le_exp (2000*p)
  calc
    _ ≤ Real.exp (((10*p:ℕ):ℝ)*(ell:ℝ))*Real.exp ((2000*p:ℕ):ℝ)*
        Real.exp (-(3*(p:ℝ))*M/200) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hAp hBp (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((((10*p:ℕ):ℝ)*(ell:ℝ))+((2000*p:ℕ):ℝ)-(3*(p:ℝ))*M/200) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by push_cast; linarith only [htail])
    _ < (1:ℝ)/16 := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (16:ℝ)]

theorem root_coverage_numeric96 :
    ((1+s96*P96:ℕ):ℝ)^(10*p96)*(2:ℝ)^(2000*p96)*
      Real.exp (-(3*(p96:ℝ))*M96/200)<(1:ℝ)/16 := by
  apply root_coverage_numeric p96 s96 P96 M96 228 appendixA_coverage_num.1.le
  have hp : (1:ℝ)≤(p96:ℝ) := by
    exact_mod_cast (show (1:ℕ)≤p96 by decide)
  have hM : (M96:ℝ)=393216 := by norm_num [M96]
  rw [hM]
  linarith only [hp]

theorem root_coverage_numeric_general (d : ℕ) (hd : 128≤d)
    (hP : PGeneral d≤2^(d/8)) :
    ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)*(2:ℝ)^(2000*pGeneral d)*
      Real.exp (-(3*(pGeneral d:ℝ))*MGeneral d/200)<(1:ℝ)/16 := by
  apply root_coverage_numeric (pGeneral d) (sGeneral d) (PGeneral d) (MGeneral d) (3*d)
  · exact (general_list_base_upper d hP).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have hp : (1:ℝ)≤(pGeneral d:ℝ) := by
      exact_mod_cast (show (1:ℕ)≤pGeneral d from Nat.pow_pos (by decide))
    have hd' : (128:ℝ)≤d := by exact_mod_cast hd
    have hdp := mul_le_mul_of_nonneg_right hd' (by linarith : 0≤(pGeneral d:ℝ))
    unfold MGeneral
    push_cast
    nlinarith only [hp,hdp]

end DoubleCritical.ExplicitGrowth

namespace DoubleCritical.SpecialForms

open IncidencePlane ExplicitGrowth ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

theorem root_bad_coverage_small
    (hnum : ((1+Fintype.card (BinName (3^(d-1)))*
      Fintype.card (Phases (Block E m) d):ℕ):ℝ)^(10*3^(d-1))*
      (2:ℝ)^(2000*3^(d-1))*Real.exp (-(3*((3^(d-1):ℕ):ℝ))*m/200)<(1:ℝ)/16) :
    16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A) := by
  have hb := root_bad_coverage_bound hc hroom A hd G hclique
  push_cast at hnum
  have hh := mul_le_mul_of_nonneg_left hnum.le
    (Nat.cast_nonneg (Fintype.card (RootPhaseSamples A)))
  push_cast at hb hh
  have he : ((rootBadCoverageSet hc hroom A hd G hclique).card:ℝ) ≤
      (Fintype.card (RootPhaseSamples A):ℝ)/16 :=
    hb.trans (by simpa only [mul_assoc,div_eq_mul_inv,one_mul] using hh)
  have hf : (16:ℝ)*((rootBadCoverageSet hc hroom A hd G hclique).card:ℝ)≤
      Fintype.card (RootPhaseSamples A) := by linarith
  exact_mod_cast hf

theorem root_bad_coverage_general (h128 : 128≤d)
    (hP : PGeneral d≤2^(d/8)) (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A) := by
  apply root_bad_coverage_small hc hroom A hd G hclique
  rw [actual_general_name_count,actual_general_phase_count hD hm,hm]
  simpa only [pGeneral,Nat.cast_mul,Nat.cast_ofNat] using root_coverage_numeric_general d h128 hP

theorem root_bad_coverage_small96 (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96) :
    16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A) := by
  have hK : Fintype.card (Block E m)=m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1)=p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3=f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  have hP : Fintype.card (Phases (Block E m) d)=P96 := by
    change Fintype.card (Block E m × TernaryLevel d)=_
    rw [Fintype.card_prod,phase_count_per_root,hK,hf,Nat.mul_comm]
    rfl
  apply root_bad_coverage_small hc hroom A hd G hclique
  rw [coverage_name_card,hP,hp,hm]
  simpa only [s96,Nat.cast_mul,Nat.cast_ofNat] using root_coverage_numeric96

end DoubleCritical.SpecialForms
