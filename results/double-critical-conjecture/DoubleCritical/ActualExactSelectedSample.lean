module

public import DoubleCritical.ActualFiveEventBounds
public import DoubleCritical.ExactSelectedSample
import Lean.Elab.Tactic.Omega

/-! The two exact selected realization conclusions for one common complete
sample, from the actual general and dedicated dimension-96 five bounds. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}

variable (hc : Fintype.card E = 2*half) (hroom : (6*d+3)*3*q ≤ half)
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

/-- General constructor dimensions select one actual good sample,
preserving its designated witnesses and sampled block types. -/
theorem sample_with_actual_general_conditions_exact_realization
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  have hlow := cert.lower
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hq5 : q=5*d := by simpa only [qGeneral] using hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions_exact_realization hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_general hc hroom A hd G hclique cert hD hm hq)

/-- The separate Appendix A case uses the exact original d=96 constants,
not the general certificate whose lower bound excludes this dimension. -/
theorem sample_with_actual_small96_conditions_exact_realization
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      ∃ T : (sampleGraph A hc hroom hd G hclique ω).Types H,
      ∃ _S : (sampleGraph A hc hroom hd G hclique ω).Separators H,
        H.witness = sampleWitnesses A hc hroom hd ω ∧ T.blockType = ω.2.2 := by
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hmin : 1≤h := by omega
  have hq0 : q=480 := hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions_exact_realization hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_small96 hc hroom A hd G hclique hD hm hd96 hq hh)

end DoubleCritical.SpecialForms
