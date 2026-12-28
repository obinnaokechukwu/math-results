module

public import DoubleCritical.GeneralProbabilityEnvelope
public import DoubleCritical.PrivateCover.NarrowField
public import DoubleCritical.AppendixAConstants
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Exact common numerical dimension and least-power field for Lemma 5.1.
No sample, event-avoidance, or finite-field existence premise is assumed. -/
@[expose] public section
namespace DoubleCritical.ExplicitGrowth

open DoubleCritical.PrivateCover.Narrow DoubleCritical.ExplicitConstants

/-- Least sufficient general dimension, not least dimension of all good graphs. -/
theorem lemma51_least_general_dimension (h c : ℕ) :
    ∃ d : ℕ, 10*h+c+10≤d ∧ GeneralNumericCertificate d h ∧
      ∀ e : ℕ, 10*h+c+10≤e → GeneralNumericCertificate e h → d≤e := by
  classical
  let ex := choose_general_numeric_certificate h (10*h+c+10)
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun e he hn=>Nat.find_min' ex ⟨he,hn⟩⟩

noncomputable def lemma51Exponent (d : ℕ) : ℕ :=
  leastPowerExponent (6*fGeneral d*qGeneral d)

abbrev Lemma51Field (d : ℕ) := RootField (lemma51Exponent d)

noncomputable def lemma51Half (d : ℕ) : ℕ := 2^(lemma51Exponent d-1)

@[instance_reducible]
noncomputable def lemma51FieldFintype (d : ℕ) : Fintype (Lemma51Field d) :=
  Fintype.ofFinite _

theorem lemma51_exponent_pos {d : ℕ} (hd : 1≤d) :
    0<lemma51Exponent d := by
  have hf : 0<fGeneral d := by unfold fGeneral; omega
  have hq : 0<qGeneral d := by unfold qGeneral; omega
  have hm : 0<fGeneral d*qGeneral d := Nat.mul_pos hf hq
  have hbig : 1<6*fGeneral d*qGeneral d := by rw [Nat.mul_assoc]; omega
  have he := least_power_above (6*fGeneral d*qGeneral d)
  by_contra hn
  have hz : lemma51Exponent d=0 := by omega
  change 6*fGeneral d*qGeneral d≤2^lemma51Exponent d at he
  rw [hz,pow_zero] at he
  omega

theorem lemma51_field_natcard {d : ℕ} (hd : 1≤d) :
    Nat.card (Lemma51Field d)=DGeneral d := by
  exact rootField_card (lemma51Exponent d) (Nat.ne_of_gt (lemma51_exponent_pos hd))

theorem lemma51_field_card {d : ℕ} (hd : 1≤d) :
    @Fintype.card (Lemma51Field d) (lemma51FieldFintype d)=DGeneral d := by
  let : Fintype (Lemma51Field d) := lemma51FieldFintype d
  rw [← Nat.card_eq_fintype_card]
  exact lemma51_field_natcard hd

theorem lemma51_field_half {d : ℕ} (hd : 1≤d) :
    DGeneral d=2*lemma51Half d := by
  change 2^lemma51Exponent d=2*2^(lemma51Exponent d-1)
  have hp := lemma51_exponent_pos hd
  calc
    _ = 2^(lemma51Exponent d-1+1) := congrArg (fun e : ℕ=>2^e) (by omega)
    _ = 2*2^(lemma51Exponent d-1) := by rw [pow_succ']

theorem lemma51_field_room {d : ℕ} (hd : 1≤d) :
    fGeneral d*3*qGeneral d≤lemma51Half d := by
  have he := least_power_above (6*fGeneral d*qGeneral d)
  change 6*fGeneral d*qGeneral d≤DGeneral d at he
  rw [lemma51_field_half hd] at he
  have hmul : 6*fGeneral d*qGeneral d=2*(fGeneral d*3*qGeneral d) := by ring
  rw [hmul] at he
  omega

theorem lemma51_least_power {d e : ℕ}
    (he : 6*fGeneral d*qGeneral d≤2^e) :
    DGeneral d≤2^e := by
  have h : lemma51Exponent d≤e :=
    Nat.find_min' (power_above (6*fGeneral d*qGeneral d)) he
  exact Nat.pow_le_pow_right (by decide : 0<2) h

theorem lemma51_exponent96 : lemma51Exponent 96=21 := by
  have hle : lemma51Exponent 96≤21 :=
    Nat.find_min' (power_above (6*fGeneral 96*qGeneral 96)) (by decide)
  have he := least_power_above (6*fGeneral 96*qGeneral 96)
  change 6*fGeneral 96*qGeneral 96≤2^lemma51Exponent 96 at he
  by_contra hn
  have h20 : lemma51Exponent 96≤20 := by omega
  have hb : (2:ℕ)^lemma51Exponent 96≤2^20 :=
    Nat.pow_le_pow_right (by decide) h20
  have hc : (2:ℕ)^20<6*fGeneral 96*qGeneral 96 := by decide
  exact (Nat.not_lt_of_ge (he.trans hb)) hc

/- Keep the exponent and all derived products symbolic until the final
   substitution. In particular the kernel never needs to evaluate a
   closed Nat.find to see that the field bound has the intended value. -/
private theorem lemma51_parameters_transport
    (d k p s f q M D half m P n : ℕ)
    (hk : lemma51Exponent d=k) (hp : pGeneral d=p)
    (hf : fGeneral d=f) (hq : qGeneral d=q) (hM : MGeneral d=M)
    (hs : 9*p=s) (hD : 2^k=D) (hh : 2^(k-1)=half)
    (hm : 2*D^2*M=m) (hP : f*m=P) (hn : 3*p*m=n) :
    pGeneral d=p ∧ sGeneral d=s ∧ fGeneral d=f ∧
      qGeneral d=q ∧ MGeneral d=M ∧ DGeneral d=D ∧
      lemma51Half d=half ∧ mGeneral d=m ∧ PGeneral d=P ∧ nGeneral d=n := by
  have hD' : DGeneral d=D := by
    change 2^lemma51Exponent d=D
    rw [hk]
    exact hD
  have hh' : lemma51Half d=half := by
    unfold lemma51Half
    rw [hk]
    exact hh
  have hs' : sGeneral d=s := by
    unfold sGeneral
    rw [hp]
    exact hs
  have hm' : mGeneral d=m := by
    unfold mGeneral
    rw [hD',hM]
    exact hm
  have hP' : PGeneral d=P := by
    unfold PGeneral
    rw [hf,hm']
    exact hP
  have hn' : nGeneral d=n := by
    unfold nGeneral
    rw [hp,hm']
    exact hn
  exact ⟨hp,hs',hf,hq,hM,hD',hh',hm',hP',hn'⟩

set_option maxRecDepth 2048 in
/-- Appendix A is the separate unmarked branch; no general certificate at 96. -/
theorem lemma51_parameters96 :
    pGeneral 96=p96 ∧ sGeneral 96=s96 ∧ fGeneral 96=f96 ∧
    qGeneral 96=q96 ∧ MGeneral 96=M96 ∧ DGeneral 96=D96 ∧
    lemma51Half 96=2^20 ∧ mGeneral 96=m96 ∧ PGeneral 96=P96 ∧
    nGeneral 96=n96 := by
  exact lemma51_parameters_transport 96 21 p96 s96 f96 q96 M96 D96
    (2^20) m96 P96 n96 lemma51_exponent96
    (show pGeneral 96=p96 from rfl)
    (show fGeneral 96=f96 from rfl)
    (show qGeneral 96=q96 from rfl)
    (show MGeneral 96=M96 from rfl)
    (show 9*p96=s96 from rfl)
    (show 2^21=D96 from rfl)
    (show 2^(21-1)=2^20 from rfl)
    (show 2*D96^2*M96=m96 from rfl)
    (show f96*m96=P96 from rfl)
    (show 3*p96*m96=n96 from rfl)


end DoubleCritical.ExplicitGrowth
