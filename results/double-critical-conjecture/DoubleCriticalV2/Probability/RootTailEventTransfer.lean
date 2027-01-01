module

public import DoubleCriticalV2.Probability.RootTailNumeric
public import DoubleCriticalV2.Probability.RootEventTransfer
public import DoubleCriticalV2.Probability.RootCoverageNumeric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! Arbitrary fixed-d four-event transfer using the new eventual scalar
certificate. The old full-sample events 1,2,4 are carried through the
exact bit-independent cardinality identity. No old type/coverage event. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure
open ExplicitGrowth ExplicitConstants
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

theorem actual_bad_recognition_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16*(badSets hc hroom A hd G hclique 1).card≤Fintype.card (PhaseSamples A) := by
  have hK : Fintype.card (Block E m) = mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  obtain ⟨hV0,hB0,hP0⟩ := recognition_actual_card_identities (E:=E) (m:=m) hd
  have hV : Fintype.card (Vertices (Block E m) d) = nGeneral d := by
    rw [hV0,hK]
    unfold nGeneral pGeneral
    ac_rfl
  have hB : Fintype.card (BinName (3^(d-1))) = sGeneral d := hB0
  have hP : Fintype.card (Phases (Block E m) d) = PGeneral d :=
    hP0.trans (congrArg (fun k : ℕ => (6*d+3)*k) hK)
  apply actual_bad_recognition_small A hc hroom hd G hclique
  rw [hV,hB,hP,hK]
  exact cert.recognitionBound.le

theorem actual_bad_diffuse_tail
    (cert : RootTailCertificate d h)
    (hD : Fintype.card E = DGeneral d) (hm : m = MGeneral d) :
    16 * (badSets hc hroom A hd G hclique 2).card ≤
      Fintype.card (PhaseSamples A) := by
  have hV := diffuse_general_vertices (E := E) (m := m) (d := d) hd hD hm
  have hP := diffuse_general_phases (E := E) (m := m) (d := d) hD hm
  have hN : 0 < Fintype.card (Vertices (Block E m) d) :=
    Fintype.card_pos_iff.mpr ⟨(b₀,fun _ => 0)⟩
  have hp : 3^(d-1) = pGeneral d := rfl
  have hnum : 200*Fintype.card (Phases (Block E m) d) ≤ 2*3^(d-1) := by
    apply diffuse_base_le (Fintype.card (Vertices (Block E m) d))
      (200*Fintype.card (Phases (Block E m) d)) (2*3^(d-1)) hN
    rw [hV,hP,hp]
    exact cert.diffuseBound
  have hV' : Fintype.card (DV (E:=E) (m:=m) (d:=d)) = nGeneral d := hV
  have hP' : Fintype.card (DP (E:=E) (m:=m) (d:=d)) = PGeneral d := hP
  have hr := actual_bad_diffuse200_raw A hc hroom hd G hclique hnum
  apply diffuse_count_small (badSets hc hroom A hd G hclique 2).card
    (Fintype.card (PhaseSamples A)) (Fintype.card (DV (E:=E) (m:=m) (d:=d)))
    (200*Fintype.card (DP (E:=E) (m:=m) (d:=d))) (2*3^(d-1))
    (Nat.mul_pos (by decide : 0 < (2:ℕ)) (Nat.pow_pos (n:=d-1) (by decide : 0 < (3:ℕ))))
  · exact hr
  · rw [hV',hP',hp]
    exact cert.diffuseBound

theorem actual_bad_missing_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) (hq : q=qGeneral d) :
    16*(badSets hc hroom A hd G hclique 4).card≤Fintype.card (PhaseSamples A) := by
  have hB : Fintype.card (BinName (3^(d-1)))=sGeneral d := by
    simp [BinName,sGeneral,pGeneral,Fintype.card_prod]
  have hK : Fintype.card (Block E m)=mGeneral d := by
    rw [block_card (E:=E) m,hD,hm]
    unfold mGeneral
    ac_rfl
  have hP : Fintype.card (Phases (Block E m) d)=PGeneral d := by
    change Fintype.card (Block E m × TernaryLevel d)=PGeneral d
    rw [Fintype.card_prod,phase_count_per_root,hK]
    unfold PGeneral fGeneral
    ac_rfl
  have hΩcard : (0:ℝ)<(Fintype.card (PhaseSamples A):ℝ) := by exact_mod_cast phase_samples_card_pos A
  have hbr (b p a t b' p' a' t' num den : ℕ)
      (hb' : b=b') (hp' : p=p') (ha' : a=a') (ht' : t=t')
      (hnum : b'*(1+b'*p')*2^a'=num) (hden : 12^(a'-200-t')=den) :
      ((b:ℝ)*(1+(p:ℝ)*(b:ℝ))*2^a)/12^(a-200-t) = (num:ℝ)/(den:ℝ) := by
    rw [hb',hp',ha',ht',← hnum,← hden]
    push_cast
    ring
  have hb : missingBracket (E:=E) (m:=m) (d:=d) (q:=q) (h:=h)=
      (generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ) :=
    hbr (Fintype.card (BinName (3^(d-1)))) (Fintype.card (Phases (Block E m) d)) q h (sGeneral d) (PGeneral d) (qGeneral d) h
      (generalBracketNum d) (generalBracketDen d h) hB hP hq rfl
      (show sGeneral d*(1+sGeneral d*PGeneral d)*2^qGeneral d=generalBracketNum d from rfl)
      (show 12^(qGeneral d-200-h)=generalBracketDen d h from rfl)
  have hr := actual_bad_missing_probability hc hroom A hd G hclique
  rw [hP,hb] at hr
  have hlt := hr.trans_lt (cert.missingBound (3^(d-1)/4))
  have hh' := (div_lt_iff₀ hΩcard).mp hlt
  have hfin : (16:ℝ)*((badSets hc hroom A hd G hclique 4).card:ℝ)≤(Fintype.card (PhaseSamples A):ℝ) := by linarith
  exact_mod_cast hfin

theorem root_bad_recognition_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 1).card≤Fintype.card (RootPhaseSamples A) :=
  root_bad_event_small hc hroom A hd G hclique 1 (Or.inl rfl)
    (actual_bad_recognition_tail hc hroom A hd G hclique cert hD hm)

theorem root_bad_diffuse_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 2).card≤Fintype.card (RootPhaseSamples A) :=
  root_bad_event_small hc hroom A hd G hclique 2 (Or.inr (Or.inl rfl))
    (actual_bad_diffuse_tail hc hroom A hd G hclique cert hD hm)

theorem root_bad_coverage_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) :
    16*(rootBadCoverageSet hc hroom A hd G hclique).card≤Fintype.card (RootPhaseSamples A) :=
  root_bad_coverage_general hc hroom A hd G hclique (by have := cert.lower; omega)
    cert.phaseBound hD hm

theorem root_bad_missing_tail (cert : RootTailCertificate d h)
    (hD : Fintype.card E=DGeneral d) (hm : m=MGeneral d) (hq : q=qGeneral d) :
    16*(rootPullbackBad hc hroom A hd G hclique 4).card≤Fintype.card (RootPhaseSamples A) :=
  root_bad_event_small hc hroom A hd G hclique 4 (Or.inr (Or.inr rfl))
    (actual_bad_missing_tail hc hroom A hd G hclique cert hD hm hq)

end DoubleCritical.SpecialForms
