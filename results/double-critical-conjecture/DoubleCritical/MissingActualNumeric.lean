module

public import DoubleCritical.GeneralProbabilityEnvelope
public import DoubleCritical.MissingNumeric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact event (13) for the actual constructor dimensions, in the
original full PhaseSamples. The fixed96 branch is separate from the
general numerical certificate. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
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

theorem actual_bad_missing_general (cert : GeneralNumericCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) (hq : q=qGeneral d) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card Ω := by
  have hB : Fintype.card B=sGeneral d := by
    simp [BinName,sGeneral,pGeneral,Fintype.card_prod]
  have hK : Fintype.card (Block E m)=mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  have hP : Fintype.card P=PGeneral d := by
    change Fintype.card (Block E m × TernaryLevel d)=PGeneral d
    rw [Fintype.card_prod,phase_count_per_root,hK]
    unfold PGeneral fGeneral
    ac_rfl
  have hΩ : (0:ℝ)<(Fintype.card Ω:ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hbr (b p a t b' p' a' t' num den : ℕ)
      (hb' : b=b') (hp' : p=p') (ha' : a=a') (ht' : t=t')
      (hnum : b'*(1+b'*p')*2^a'=num) (hden : 12^(a'-200-t')=den) :
      ((b:ℝ)*(1+(p:ℝ)*(b:ℝ))*2^a)/12^(a-200-t) = (num:ℝ)/(den:ℝ) := by
    rw [hb',hp',ha',ht',← hnum,← hden]
    push_cast
    ring
  have hb : missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h)=
      (generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ) :=
    hbr (Fintype.card B) (Fintype.card P) q h (sGeneral d) (PGeneral d) (qGeneral d) h
      (generalBracketNum d) (generalBracketDen d h) hB hP hq rfl
      (show sGeneral d*(1+sGeneral d*PGeneral d)*2^qGeneral d=generalBracketNum d from rfl)
      (show 12^(qGeneral d-200-h)=generalBracketDen d h from rfl)
  have hr := actual_bad_missing_probability hc hroom A hd G hclique
  rw [hP,hb] at hr
  have hlt := hr.trans_lt (cert.missingBound (3^(d-1)/4))
  have hh' := (div_lt_iff₀ hΩ).mp hlt
  have hfin : (16:ℝ)*((badSets hc hroom A hd G hclique 4).card:ℝ)≤(Fintype.card Ω:ℝ) := by linarith
  exact_mod_cast hfin

/-- Actual finite dimensions for the unmarked d=96 branch. -/
theorem actual_bad_missing_small96_of_dimensions
    (hD : Fintype.card E=D96) (hm : m=M96) (hd96 : d=96)
    (hq : q=q96) (hh : h=3) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card Ω := by
  have hK : Fintype.card (Block E m)=m96 := by
    rw [block_card (E:=E) m,hD,hm]
    unfold m96
    ac_rfl
  have hp : 3^(d-1)=p96 := congrArg (fun j : ℕ => 3^(j-1)) hd96
  have hf : 6*d+3=f96 := congrArg (fun j : ℕ => 6*j+3) hd96
  have hB0 : Fintype.card B=9*3^(d-1) := by
    change Fintype.card (Fin 9 × Fin (3^(d-1))) = _
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hP0 : Fintype.card P=(6*d+3)*Fintype.card (Block E m) := by
    change Fintype.card (Block E m × TernaryLevel d) = _
    rw [Fintype.card_prod,phase_count_per_root,Nat.mul_comm]
  have hB : Fintype.card B=s96 :=
    hB0.trans (congrArg (fun p : ℕ => 9*p) hp)
  have hP : Fintype.card P=P96 :=
    hP0.trans (congrArg₂ (fun f k : ℕ => f*k) hf hK)
  exact actual_bad_missing_small96 hc hroom A hd G hclique hP hB hq hh

end DoubleCritical.SpecialForms
