module
public import Erdos1189.DigitModel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Fixed parameters chosen before the cutoff variable tends to infinity.
All strict gaps and the two normalized small-factor losses are recorded
explicitly, including the fixed moment order and the actual padded length. -/
structure ConstructionParameters (ε C:ℝ) where
  eta : ℝ
  alpha : ℝ
  mu : ℝ
  lam : ℝ
  delta : ℝ
  theta : ℝ
  h : ℕ
  moment : ℕ
  eta_pos : 0<eta
  eta_small : eta<1/20
  eta_loss : eta≤ε/1000
  alpha_pos : 0<alpha
  alpha_gap : alpha<eta/10
  alpha_loss : alpha≤ε/(1000*(C+1))
  mu_pos : 0<mu
  mu_gap : mu<alpha/10
  lam_pos : 0<lam
  lam_gap : lam<mu/10
  delta_pos : 0<delta
  delta_gap : delta<lam/10
  delta_loss : delta≤ε*lam/1000
  h_eq : h=⌈1/delta⌉₊
  h_large : 1≤delta*(h:ℝ)
  theta_pos : 0<theta
  theta_loss : (h:ℝ)*theta≤ε/1000
  moment_gap : 6<(moment:ℝ)*(mu/2-lam)

theorem construction_parameters_exist (ε C:ℝ) (he:0<ε) (hC:0≤C) :
    Nonempty (ConstructionParameters ε C) := by
  let η:=min (1/100:ℝ) (ε/1000)
  have hη:0<η:=lt_min (by norm_num) (by positivity)
  have hηs:η<1/20:=(min_le_left _ _).trans_lt (by norm_num)
  let α:=min (η/100) (ε/(1000*(C+1)))
  have hα:0<α:=lt_min (by positivity) (by positivity)
  have hαg:α<η/10:=(min_le_left _ _).trans_lt (by linarith)
  let μ:=α/100
  have hμ:0<μ:=by unfold μ;positivity
  let lam:=μ/100
  have hlam:0<lam:=by unfold lam;positivity
  let δ:=min (lam/100) (ε*lam/1000)
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  have hδg:δ<lam/10:=(min_le_left _ _).trans_lt (by linarith)
  let h:=⌈1/δ⌉₊
  have hh:1≤δ*(h:ℝ):=by
    have ht:1/δ≤(h:ℝ):=Nat.le_ceil _
    have heq:= (div_le_iff₀ hδ).mp ht
    simpa only [mul_comm] using heq
  let θ:=ε/(1000*((h:ℝ)+1))
  have hθ:0<θ:=by unfold θ;positivity
  have hθs:(h:ℝ)*θ≤ε/1000:=by
    unfold θ
    have hh0:0<1000*((h:ℝ)+1):=by positivity
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hh0).mpr
    nlinarith
  have hgap:0<μ/2-lam:=by unfold lam;linarith
  let m:=⌈6/(μ/2-lam)⌉₊+1
  have hm:6<(m:ℝ)*(μ/2-lam):=by
    have hceil:6/(μ/2-lam)≤(⌈6/(μ/2-lam)⌉₊:ℝ):=Nat.le_ceil _
    have hlt:6/(μ/2-lam)<(m:ℝ):=by dsimp [m];rw [Nat.cast_add,Nat.cast_one];linarith
    exact (div_lt_iff₀ hgap).mp hlt
  exact ⟨⟨η,α,μ,lam,δ,θ,h,m,hη,hηs,min_le_right _ _,hα,hαg,min_le_right _ _,
    hμ,(by unfold μ;linarith),hlam,(by unfold lam;linarith),hδ,hδg,min_le_right _ _,rfl,hh,hθ,hθs,hm⟩⟩

theorem ConstructionParameters.eta_control {ε C:ℝ} (P:ConstructionParameters ε C) :
    3*P.delta<P.eta/3 ∧ 2*P.mu<4*P.eta/3 ∧
    P.mu<P.alpha ∧ P.lam<P.mu/2 ∧ P.delta<P.lam ∧ 2*P.delta≤1/2 ∧
    P.mu<P.eta/2 ∧ 0<P.h := by
  have hη:=P.eta_small
  have hα:=P.alpha_gap
  have hμ:=P.mu_gap
  have hlam:=P.lam_gap
  have hδ:=P.delta_gap
  have hδ0:=P.delta_pos
  have hD:=P.h_large
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  by_contra! h
  have he:P.h=0:=by omega
  simp [he] at hD
  linarith

/-- The exact discarded upper-prime interval has a limiting reciprocal
mass small with η. -/
theorem ConstructionParameters.upper_prime_loss {ε C:ℝ} (P:ConstructionParameters ε C) :
    -Real.log (1-2*P.eta)≤ε/250 := by
  have hη:=P.eta_pos
  have hηs:=P.eta_small
  have hPos:0<1-2*P.eta:=by linarith
  have h:=Real.log_le_sub_one_of_pos (one_div_pos.mpr hPos)
  rw [Real.log_div one_ne_zero hPos.ne',Real.log_one,zero_sub] at h
  have he:1/(1-2*P.eta)-1≤4*P.eta:=by
    have heq:1/(1-2*P.eta)-1=2*P.eta/(1-2*P.eta) :=by field_simp; ring
    rw [heq]
    apply (div_le_iff₀ hPos).mpr
    nlinarith [mul_nonneg hη.le (show 0≤1-4*P.eta by linarith)]
  exact h.trans (he.trans (by linarith [P.eta_loss]))

/-- Explicit Bernoulli-style margin cost; no limit or θ choice is assumed. -/
theorem margin_fraction_bound (θ:ℝ) (hθ:0≤θ) (h:ℕ) :
    1-1/(1+θ)^h≤(h:ℝ)*θ := by
  have hp:0<1+θ:=by linarith
  have hstep:1-(1+θ)⁻¹≤θ:=by
    have he:1-(1+θ)⁻¹=θ/(1+θ) :=by field_simp; ring
    rw [he]
    exact (div_le_iff₀ hp).mpr (by nlinarith)
  induction h with
  | zero=>simp
  | succ h ih=>
    have hInv:0≤(1+θ)⁻¹:=inv_nonneg.mpr hp.le
    simp only [one_div] at ih ⊢
    rw [pow_succ,mul_inv]
    have hInvle:(1+θ)⁻¹≤1:=(inv_le_one₀ hp).mpr (by linarith)
    have he:1-((1+θ)^h)⁻¹*(1+θ)⁻¹=
      1-(1+θ)⁻¹+(1+θ)⁻¹*(1-((1+θ)^h)⁻¹):=by ring
    rw [he,Nat.cast_succ]
    have hih:=mul_le_mul_of_nonneg_left ih hInv
    have hL' :=mul_le_mul_of_nonneg_right hInvle (mul_nonneg (Nat.cast_nonneg h) hθ)
    nlinarith

end Erdos1189
