module

public import DoubleCritical.GeneralProbabilityEnvelope
public import DoubleCritical.CoverageListUnion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The actual event (12), specialized to the original Appendix A dimensions
and to the existing general numerical certificate on the same PhaseSamples. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Fintype E]
variable {m d : ℕ}

theorem actual_general_name_count : Fintype.card (BinName (3^(d-1)))=sGeneral d := by
  simp [BinName,sGeneral,pGeneral,Fintype.card_prod]

theorem actual_general_phase_count (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    Fintype.card (Phases (Block E m) d)=PGeneral d := by
  have hK : Fintype.card (Block E m) = mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  change Fintype.card (Block E m × TernaryLevel d) = PGeneral d
  rw [Fintype.card_prod,phase_count_per_root,hK]
  unfold PGeneral fGeneral
  ac_rfl

variable [Field E] [DecidableEq E]
variable {q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "Ω" => PhaseSamples A

theorem actual_bad_coverage_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card Ω := by
  have hP := actual_general_phase_count (E:=E) (m:=m) (d:=d) hD hm
  have hB := actual_general_name_count (d:=d)
  have hr := actual_bad_coverage_bound hc hroom A hd G hclique
  have hJ : Fintype.card (P×Fin m)=MGeneral d*PGeneral d := by
    rw [Fintype.card_prod,Fintype.card_fin,hP,hm,Nat.mul_comm]
  have hf : listCoverageFactor (E:=E) (m:=m) (d:=d)=
      ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)*
      Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200) := by
    rw [listCoverageFactor,hB,hJ,hm]
    unfold pGeneral
    push_cast
    rfl
  rw [hP,hB,hf,Nat.mul_comm (PGeneral d) (sGeneral d),mul_assoc] at hr
  have hh := mul_le_mul_of_nonneg_left cert.coverageBound.le (Nat.cast_nonneg (Fintype.card Ω))
  have he : ((badSets hc hroom A hd G hclique 3).card:ℝ)≤(Fintype.card Ω:ℝ)/16 :=
    hr.trans (by simpa only [pGeneral,mul_assoc,div_eq_mul_inv,mul_one,one_mul] using hh)
  have he' : (16:ℝ)*((badSets hc hroom A hd G hclique 3).card:ℝ)≤Fintype.card Ω := by linarith
  exact_mod_cast he'

/-- The fixed Appendix A bound using actual construction dimensions, rather
than assuming separately that the phase and name cardinalities match. -/
theorem actual_bad_coverage_small96_of_dimensions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card Ω := by
  have hK : Fintype.card (Block E m) = m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1) = p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3 = f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  have hB0 : Fintype.card B = 9 * 3^(d-1) := by
    change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hP0 : Fintype.card P = (6*d+3) * Fintype.card (Block E m) := by
    change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]
  have hB : Fintype.card B = s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card P = P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  exact actual_bad_coverage_small96 hc hroom A hd G hclique hP hB hm hd96

end DoubleCritical.SpecialForms
