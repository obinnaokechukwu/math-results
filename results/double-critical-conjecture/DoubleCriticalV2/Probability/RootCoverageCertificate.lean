module

public import DoubleCriticalV2.Probability.RootCoverageNumeric

/-! The existing general numerical certificate contains a strictly
stronger arithmetic bound than revised event (11). Its irrelevant old
numerical factor is at least one; this uses no old probabilistic count. -/
@[expose] public section
namespace DoubleCritical.ExplicitGrowth
open ExplicitConstants

theorem root_coverage_numeric_of_certificate {d h : ℕ}
    (cert : GeneralNumericCertificate d h) :
    ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)*(2:ℝ)^(2000*pGeneral d)*
      Real.exp (-(3*(pGeneral d:ℝ))*MGeneral d/200)<(1:ℝ)/16 := by
  let A : ℝ := ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)
  let B : ℝ := ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)
  let X : ℝ := -(3*(pGeneral d:ℝ))*MGeneral d/200
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 1≤B := by
    dsimp [B]
    apply one_le_pow₀
    exact_mod_cast (show (1:ℕ)≤sGeneral d+1 by omega)
  have hpow : (2:ℝ)^(2000*pGeneral d)≤Real.exp (2000*(pGeneral d:ℝ)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using root_two_pow_le_exp (2000*pGeneral d)
  change A*(2:ℝ)^(2000*pGeneral d)*Real.exp X < _
  calc
    _ ≤ A*Real.exp (2000*(pGeneral d:ℝ))*Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) (Real.exp_pos _).le
    _ = A*Real.exp (2000*(pGeneral d:ℝ)+X) := by rw [Real.exp_add,mul_assoc]
    _ ≤ A*B*Real.exp (2000*(pGeneral d:ℝ)+X) :=
      mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hA)
        (Real.exp_pos _).le
    _ < _ := by
      have he : 2000*(pGeneral d:ℝ)+X =
          2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200 := by
        dsimp [X]
        ring
      rw [he]
      exact cert.coverageBound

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

theorem root_bad_coverage_general_of_certificate (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A) := by
  apply root_bad_coverage_small hc hroom A hd G hclique
  rw [actual_general_name_count,actual_general_phase_count hD hm,hm]
  simpa only [pGeneral,Nat.cast_mul,Nat.cast_ofNat] using root_coverage_numeric_of_certificate cert

end DoubleCritical.SpecialForms
