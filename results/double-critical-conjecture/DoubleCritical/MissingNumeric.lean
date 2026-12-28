module

public import DoubleCritical.MissingListUnion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exact §6.6 probability bound (13) and the explicit d=96 case.
Convert the finite cardinal inequalities to ratios only after proving
that the sample space and denominator are nonzero. The geometric sum
is never evaluated at the enormous value p/4. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)

local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "Ω" => PhaseSamples A

noncomputable def missingBracket : ℝ :=
    ((Fintype.card B:ℝ)*(1+(Fintype.card P:ℝ)*(Fintype.card B:ℝ))*2^q)/12^(q-200-h)

theorem size_missing_probability (u : ℕ) (hu : 4*u≤3^(d-1)) :
    ((sizeMissingBad hc hroom A hd G hclique u).card:ℝ)/(Fintype.card Ω:ℝ) ≤
      (Fintype.card P:ℝ)*(missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^u := by
  have hΩ : (0:ℝ)<(Fintype.card Ω:ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hden : (0:ℝ)<12^((q-200-h)*u) := by positivity
  have hr := size_missing_ratio hc hroom A hd G hclique u hu
  have hr' : ((sizeMissingBad hc hroom A hd G hclique u).card:ℝ)*12^((q-200-h)*u) ≤
      ((Fintype.card P:ℝ)*(Fintype.card B:ℝ)^u*(1+(Fintype.card P:ℝ)*(Fintype.card B:ℝ))^u)*
        (Fintype.card Ω:ℝ)*2^(q*u) := by exact_mod_cast hr
  rw [missingBracket,div_pow]
  have he : ((Fintype.card B:ℝ)*(1+(Fintype.card P:ℝ)*(Fintype.card B:ℝ))*2^q)^u =
      (Fintype.card B:ℝ)^u*(1+(Fintype.card P:ℝ)*(Fintype.card B:ℝ))^u*2^(q*u) := by
    rw [mul_pow,mul_pow,pow_mul]
  rw [he,←pow_mul,←mul_div_assoc]
  apply (div_le_div_iff₀ hΩ hden).mpr
  convert hr' using 1
  ring

/-- The exact bad event 4, over all legal missing and foreign lists. -/
theorem actual_bad_missing_probability :
    ((badSets hc hroom A hd G hclique 4).card:ℝ)/(Fintype.card Ω:ℝ) ≤
      (Fintype.card P:ℝ)*∑ u∈Finset.range (3^(d-1)/4),
        (missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^(u+1) := by
  classical
  have hΩ : (0:ℝ)<(Fintype.card Ω:ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hsub := Finset.card_le_card (bad_missing_subset_sizes hc hroom A hd G hclique)
  have hsum := hsub.trans Finset.card_biUnion_le
  calc
    _ ≤ ((∑ u∈Finset.range (3^(d-1)/4),
      (sizeMissingBad hc hroom A hd G hclique (u+1)).card):ℝ)/(Fintype.card Ω:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsum) hΩ.le
    _ = ∑ u∈Finset.range (3^(d-1)/4),
      ((sizeMissingBad hc hroom A hd G hclique (u+1)).card:ℝ)/(Fintype.card Ω:ℝ) := by
      simp only [div_eq_mul_inv,Finset.sum_mul]
    _ ≤ ∑ u∈Finset.range (3^(d-1)/4),
      (Fintype.card P:ℝ)*(missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h))^(u+1) := by
      apply Finset.sum_le_sum
      intro u hmem
      exact size_missing_probability hc hroom A hd G hclique (u+1) (by
        have hu := Finset.mem_range.mp hmem
        omega)
    _ = _ := by rw [Finset.mul_sum]

/-- Concrete unmarked numerical instance. The hypotheses identify the
actual finite phase/name cardinalities and construction parameters;
they are arithmetic equalities, not any probability assumptions. -/
theorem actual_bad_missing_small96 (hP : Fintype.card P=P96) (hB : Fintype.card B=s96)
    (hq : q=q96) (hh : h=3) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card Ω := by
  have hΩ : (0:ℝ)<(Fintype.card Ω:ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hbr (b p a t b' p' a' t' num den : ℕ)
      (hb' : b=b') (hp' : p=p') (ha' : a=a') (ht' : t=t')
      (hnum : b'*(1+b'*p')*2^a'=num) (hden : 12^(a'-200-t')=den) :
      ((b:ℝ)*(1+(p:ℝ)*(b:ℝ))*2^a)/12^(a-200-t) = (num:ℝ)/(den:ℝ) := by
    rw [hb',hp',ha',ht',← hnum,← hden]
    push_cast
    ring
  have hb : missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h)=
      (bracket13Num:ℝ)/(bracket13Den:ℝ) :=
    hbr (Fintype.card B) (Fintype.card P) q h s96 P96 q96 3
      bracket13Num bracket13Den hB hP hq hh
      (show s96*(1+s96*P96)*2^q96=bracket13Num from rfl)
      (show 12^(q96-200-3)=bracket13Den from rfl)
  have hr := actual_bad_missing_probability hc hroom A hd G hclique
  rw [hP,hb] at hr
  have hlt := hr.trans_lt (appendixA_bound13_real (3^(d-1)/4))
  have hh' := (div_lt_iff₀ hΩ).mp hlt
  have hfin : (16:ℝ)*((badSets hc hroom A hd G hclique 4).card:ℝ)≤(Fintype.card Ω:ℝ) := by linarith
  exact_mod_cast hfin

end DoubleCritical.SpecialForms
