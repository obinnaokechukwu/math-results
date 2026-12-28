module

public import DoubleCritical.PhaseTypeExposure
public import DoubleCritical.RecognitionActualNumeric
public import DoubleCritical.DiffuseActualNumeric96
public import DoubleCritical.CoverageActualNumeric
public import DoubleCritical.MissingActualNumeric
public import DoubleCritical.SampleAvoidanceBridge
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! The five actual event inequalities in one and the same PhaseSamples.
No conditioning on success, and no numerical probability premise.
General d and the separate Appendix A dimension 96 are both covered. -/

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

theorem actual_five_bad_sets_general
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) :
    ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤
      Fintype.card (PhaseSamples A) := by
  have h0 : 16*(badSets hc hroom A hd G hclique 0).card ≤
      Fintype.card (PhaseSamples A) := by
    have hP := actual_general_phase_count (E:=E) (m:=m) (d:=d) hD hm
    have hB := actual_general_name_count (d:=d)
    apply actual_bad_type_small hc hroom A hd G hclique
    rw [Fintype.card_prod,hP,hB,hq]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.add_comm]
      using cert.typeBound.le
  have h1 := actual_bad_recognition_general (A:=A) (hc:=hc) (hroom:=hroom)
    (hd:=hd) (G:=G) (hclique:=hclique) cert hD hm
  have h2 := actual_bad_diffuse_general hc hroom A hd G hclique cert hD hm
  have h3 := actual_bad_coverage_general hc hroom A hd G hclique cert hD hm
  have h4 := actual_bad_missing_general hc hroom A hd G hclique cert hD hm hq
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases hi with e|e|e|e|e
  · have he : i=(0:Fin 5) := Fin.ext e
    subst i
    exact h0
  · have he : i=(1:Fin 5) := Fin.ext e
    subst i
    exact h1
  · have he : i=(2:Fin 5) := Fin.ext e
    subst i
    exact h2
  · have he : i=(3:Fin 5) := Fin.ext e
    subst i
    exact h3
  · have he : i=(4:Fin 5) := Fin.ext e
    subst i
    exact h4

theorem actual_five_bad_sets_small96
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) :
    ∀ i : Fin 5,16*(badSets hc hroom A hd G hclique i).card≤
      Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m)=m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have h0 := actual_bad_type_small96 hc hroom A hd G hclique hd96 hq hK
  have h1 := actual_bad_recognition_small96 (A:=A) (hc:=hc) (hroom:=hroom)
    (hd:=hd) (G:=G) (hclique:=hclique) hD hm hd96
  have h2 := actual_bad_diffuse_small96 hc hroom A hd G hclique hD hm hd96
  have h3 := actual_bad_coverage_small96_of_dimensions hc hroom A hd G hclique hD hm hd96
  have h4 := actual_bad_missing_small96_of_dimensions hc hroom A hd G hclique hD hm hd96 hq hh
  intro i
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
  rcases hi with e|e|e|e|e
  · have he : i=(0:Fin 5) := Fin.ext e
    subst i
    exact h0
  · have he : i=(1:Fin 5) := Fin.ext e
    subst i
    exact h1
  · have he : i=(2:Fin 5) := Fin.ext e
    subst i
    exact h2
  · have he : i=(3:Fin 5) := Fin.ext e
    subst i
    exact h3
  · have he : i=(4:Fin 5) := Fin.ext e
    subst i
    exact h4

/-- General constructor dimensions give one actual good sample, using
the admitted SAB selection theorem and the original complete product. -/
theorem sample_with_actual_general_conditions
    (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m=MGeneral d)
    (hq : q=qGeneral d) (hmin : 1≤h) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  have hlow := cert.lower
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hq5 : q=5*d := by simpa only [qGeneral] using hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_general hc hroom A hd G hclique cert hD hm hq)

/-- The separate Appendix A case uses the exact original d=96 constants,
not the general certificate whose lower bound excludes this dimension. -/
theorem sample_with_actual_small96_conditions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) (hM : M.card≤h) :
    ∃ ω : PhaseSamples A,
      ∃ H : (sampleGraph A hc hroom hd G hclique ω).Conditions
        (3^(d-1)) (9*3^(d-1)) q h,
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Types H) ∧
      Nonempty ((sampleGraph A hc hroom hd G hclique ω).Separators H) := by
  have hd4 : 4≤d := by omega
  have hpow : d-1 < (3:ℕ)^(d-1) :=
    Nat.lt_pow_self (n:=d-1) (a:=3) (by decide)
  have hpos : h<3^(d-1) := by omega
  have hp : 2≤3^(d-1) := by omega
  have hmin : 1≤h := by omega
  have hq0 : q=480 := hq
  have hparam : 2*h≤10*3^(d-1) ∧ 200+h<q := by omega
  exact sample_with_all_conditions hc hroom A hd G hclique
    hd4 hp hmin hpos hM hparam (actual_five_bad_sets_small96 hc hroom A hd G hclique hD hm hd96 hq hh)

end DoubleCritical.SpecialForms
