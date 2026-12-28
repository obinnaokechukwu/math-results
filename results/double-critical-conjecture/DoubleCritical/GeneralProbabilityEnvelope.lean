module

public import DoubleCritical.GeneralCoverageBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Simultaneous five numerical estimates for arbitrary fixed h.
The arithmetic choice d≥max(n₀,204+h) is symbolic. The certificate
records precisely the five source numerical error bounds, not any event
probability hypothesis. These are consumed by the concrete finite
counting bridges after all graph-construction parameters are identified. -/

@[expose] public section
namespace DoubleCritical.ExplicitGrowth
open ExplicitConstants
open scoped BigOperators

theorem general_geometric_bound13 (d h K : ℕ) (hd : 204+h≤d)
    (hP : PGeneral d≤2^(d/8)) :
    (PGeneral d:ℝ)*(∑ u∈Finset.range K,
      ((generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ))^(u+1)) < (1:ℝ)/16 := by
  let x : ℝ := (generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ)
  have hb := general_bound13 d h hd hP
  have hden : (0:ℝ)<(generalBracketDen d h:ℝ) := by
    exact_mod_cast (show (0:ℕ)<generalBracketDen d h from Nat.pow_pos (by decide))
  have hx : 0≤x := div_nonneg (Nat.cast_nonneg _) hden.le
  have hnum : (generalBracketNum d:ℝ)<(generalBracketDen d h:ℝ) := by exact_mod_cast hb.1
  have h1 : x<1 := by
    apply (div_lt_iff₀ hden).mpr
    simpa only [one_mul] using hnum
  have hratio0 : (16:ℝ)*(PGeneral d:ℝ)*(generalBracketNum d:ℝ)<
      (generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ) := by
    have hh : ((16*PGeneral d*generalBracketNum d:ℕ):ℝ)<
        ((generalBracketDen d h-generalBracketNum d:ℕ):ℝ) := by exact_mod_cast hb.2
    push_cast [Nat.cast_sub hb.1.le] at hh
    exact hh
  have hratio : (PGeneral d:ℝ)*(x/(1-x))<(1:ℝ)/16 := by
    dsimp [x]
    have hp : (0:ℝ)<(generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ) := sub_pos.mpr hnum
    have he : 1-(generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ)=
        ((generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ))/(generalBracketDen d h:ℝ) := by
      field_simp [hden.ne']
    rw [he,div_div_div_cancel_right₀ hden.ne',←mul_div_assoc]
    apply (div_lt_div_iff₀ hp (by norm_num : (0:ℝ)<16)).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_left (finite_positive_geom_bound x hx h1 K)
    (Nat.cast_nonneg _)).trans_lt hratio

structure GeneralNumericCertificate (d h : ℕ) : Prop where
  lower : 204+h≤d
  multipleEight : 8∣d
  typeBound : 16*PGeneral d*sGeneral d*(1+qGeneral d)*2<2^(qGeneral d)
  recognitionBound : 16*nGeneral d*sGeneral d*PGeneral d*(mGeneral d*PGeneral d)^32<(2*pGeneral d)^32
  diffuseBound : 16*nGeneral d^200*(200*PGeneral d)^640<(2*pGeneral d)^640
  coverageBound : ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)*
    ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)*
    Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200)<(1:ℝ)/16
  missingBound : ∀ K : ℕ,(PGeneral d:ℝ)*(∑ u∈Finset.range K,
    ((generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ))^(u+1))<(1:ℝ)/16

set_option exponentiation.threshold 1024 in
/-- All five numeric inequalities hold for one and the same arbitrarily
large construction dimension, with the original least-power parameter. -/
theorem choose_general_numeric_certificate (h n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ GeneralNumericCertificate d h := by
  obtain ⟨d,hd,h8,hdvd,hm,hP,hMP,hq⟩ := choose_general_margin (max n₀ (204+h))
  have hn : n₀≤d := (le_max_left _ _).trans hd
  have hh : 204+h≤d := (le_max_right _ _).trans hd
  refine ⟨d,hn,⟨hh,hdvd,?_,?_,?_,?_,?_⟩⟩
  · exact general_bound9 d h8 hP hq
  · exact general_bound10 d h8 hm hP
  · exact general_bound11 d (by omega) hm hP
  · exact general_coverage_bound12 d (by omega) hP hMP
  · intro K
    exact general_geometric_bound13 d h K hh hP

end DoubleCritical.ExplicitGrowth
