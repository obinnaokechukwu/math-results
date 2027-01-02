module
public import Erdos1189.ConstructionParameters
public import Erdos1189.ConstructionRates
public import Erdos1189.BalancedCodeCounts
public import Erdos1189.PrimeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter Finset
open scoped Topology

theorem power_gap_eventually (a b K:ℝ) (hab:a<b) (_hK:0≤K) :
    ∀ᶠ x:ℝ in atTop,K*x^a≤x^b := by
  have hGap:0<b-a:=sub_pos.mpr hab
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hGap).eventually_ge_atTop K] with x hx hlarge
  have hx0:0<x:=by linarith
  have h:=mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hx0.le a)
  rw [←Real.rpow_add hx0,sub_add_cancel] at h
  exact h

theorem control_alphabet_scalars_eventually {ε C:ℝ} (P:ConstructionParameters ε C) (K:ℝ) (hK:0≤K) :
    ∀ᶠ x:ℝ in atTop,
      let D:=⌊x^P.mu⌋₊
      0<D ∧ x^P.mu/2≤(D:ℝ) ∧
      (∀ p:ℕ,x^P.delta≤(p:ℝ)→2+2*P.h≤p) ∧
      (∀ p:ℕ,x^P.alpha≤(p:ℝ)→8*P.h*D≤p ∧ 2*D+2*P.h≤p) ∧
      (∀ l s:ℕ,((l^P.h:ℕ):ℝ)≤x^(1/2:ℝ)→x^(2*P.delta)≤(s:ℝ)→l<s) ∧
      (∀ n p u:ℕ,(n:ℝ)≤K*(u:ℝ)/Real.log x→(u:ℝ)≤(1+P.theta)*(p:ℝ)→0<p→16*P.h*n≤p) ∧
      (∀ n t:ℕ,(n:ℝ)≤x^(1/2-P.eta)→x^(1/2-P.eta/2)≤(t:ℝ)→2*D*n<t) := by
  have hG:=P.eta_control
  have hh:=hG.2.2.2.2.2.2.2
  have hμa:P.mu<P.alpha:=hG.2.2.1
  have hμeta:P.mu<P.eta/2:=hG.2.2.2.2.2.2.1
  have hPower:=power_gap_eventually P.mu P.alpha (8*(P.h:ℝ)) hμa (by positivity)
  have hSwitch:=power_gap_eventually (P.mu+(1/2-P.eta)) (1/2-P.eta/2)
    3 (by linarith) (by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop P.mu_pos).eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop P.delta_pos).eventually_ge_atTop (2+2*(P.h:ℝ)),
    (tendsto_rpow_atTop P.alpha_pos).eventually_ge_atTop (4*(P.h:ℝ)),
    hPower,hSwitch,Real.tendsto_log_atTop.eventually_ge_atTop (16*(P.h:ℝ)*K*(1+P.theta)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hD2 hpSm hpLg hPow hSw hLog hLog1
  have hx0:0<x:=by linarith
  let D:=⌊x^P.mu⌋₊
  have hDlo:x^P.mu/2≤(D:ℝ):=by
    have h:=Nat.lt_floor_add_one (x^P.mu)
    change x^P.mu<(D:ℝ)+1 at h
    linarith
  have hDhi:(D:ℝ)≤x^P.mu:=Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hDpos:0<D:=by exact_mod_cast (show 0<(D:ℝ) by linarith)
  refine ⟨hDpos,hDlo,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro p hp
    exact_mod_cast hpSm.trans hp
  · intro p hp
    have hR:8*(P.h:ℝ)*(D:ℝ)≤(p:ℝ):=(mul_le_mul_of_nonneg_left hDhi (by positivity)).trans (hPow.trans hp)
    have hRnat:8*P.h*D≤p:=by exact_mod_cast hR
    have hD4:4*D≤p:=by
      have hh1:1≤P.h:=hh
      have hstep:4*D≤(8*P.h)*D:=Nat.mul_le_mul_right _ (by omega)
      exact hstep.trans hRnat
    have hH4:4*P.h≤p:=by exact_mod_cast hpLg.trans hp
    exact ⟨hRnat,by omega⟩
  · intro l s hl hs
    by_contra! hls
    have hlR:x^(2*P.delta)≤(l:ℝ):=hs.trans (by exact_mod_cast hls)
    have hPowL:(x^(2*P.delta))^P.h≤(l:ℝ)^P.h:=pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hlR _
    have hle:(x^(2*P.delta))^P.h≤x^(1/2:ℝ):=hPowL.trans (by exact_mod_cast hl)
    have he:(x^(2*P.delta))^P.h=x^(2*P.delta*(P.h:ℝ)):=by rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le]
    rw [he] at hle
    exact (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_lt hx (by nlinarith [P.h_large]))) hle
  · intro n p u hn hu hp
    have hn':(n:ℝ)*Real.log x≤K*(u:ℝ):=(le_div_iff₀ (by linarith)).mp hn
    have h1:=mul_le_mul_of_nonneg_left hn' (show 0≤16*(P.h:ℝ) by positivity)
    have h2:=mul_le_mul_of_nonneg_left hu (show 0≤16*(P.h:ℝ)*K by positivity)
    have h3:=mul_le_mul_of_nonneg_right hLog (Nat.cast_nonneg p)
    have hhR:(16*(P.h:ℝ)*(n:ℝ))*Real.log x≤(p:ℝ)*Real.log x:=by nlinarith only [h1,h2,h3]
    exact_mod_cast (le_of_mul_le_mul_right hhR (by linarith : 0<Real.log x))
  · intro n t hn ht
    have hb : (D:ℝ)*(n:ℝ)≤x^(P.mu+(1/2-P.eta)):=by
      rw [Real.rpow_add hx0]
      exact mul_le_mul hDhi hn (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
    have hp:0<x^(P.mu+(1/2-P.eta)):=Real.rpow_pos_of_pos hx0 _
    have hhR:2*(D:ℝ)*(n:ℝ)<(t:ℝ):=by nlinarith only [hb,hSw,ht,hp]
    exact_mod_cast hhR

/-- The actual reciprocal mass of all retained primes is bounded uniformly
by a fixed constant depending only on the lower cutoff exponent. -/
theorem control_prime_reciprocal_bound (δ:ℝ) (hδ:0<δ) (hδ2:δ<1/2) :
    ∃ M:ℝ,0≤M∧∀ᶠ x:ℝ in atTop,
      ∀ T:Finset ℕ,(∀ p∈T,p.Prime∧x^δ<(p:ℝ)∧(p:ℝ)≤x^(1/2:ℝ))→
        (∑ p∈T,1/(p:ℝ))≤M := by
  obtain ⟨K,hK,hWin⟩:=primeListInterval_reciprocal_error
  let M:=Real.log ((1/2:ℝ)/δ)+2*K/Real.log 2
  refine ⟨M,by unfold M;exact add_nonneg (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))) (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop hδ).eventually_ge_atTop (2:ℝ)] with x hx ha
  intro T hT
  let a:=x^δ
  let b:=x^(1/2:ℝ)
  have hx0:0<x:=by linarith
  have hab:a≤b:=Real.rpow_le_rpow_of_exponent_le hx.le hδ2.le
  have hsub:T⊆primeListInterval a b:=fun p hp=>(primeListInterval_mem (by linarith) (by linarith)).mpr (hT p hp)
  have hS:(∑ p∈T,1/(p:ℝ))≤∑ p∈primeListInterval a b,(p:ℝ)⁻¹:=by
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
  have hl2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hLa:Real.log 2≤Real.log a:=Real.log_le_log (by norm_num) ha
  have hLb:Real.log 2≤Real.log b:=hLa.trans (Real.log_le_log (by linarith) hab)
  have hEq:Real.log (Real.log b)-Real.log (Real.log a)=Real.log ((1/2:ℝ)/δ):=by
    have hL:0<Real.log x:=Real.log_pos hx
    unfold a b
    rw [Real.log_rpow hx0,Real.log_rpow hx0,←Real.log_div (mul_pos (by norm_num) hL).ne' (mul_pos hδ hL).ne']
    congr 1
    field_simp [hδ.ne',hL.ne']
  have hErr:=(abs_le.mp (hWin a b ha hab)).2
  rw [hEq] at hErr
  have hDa:=div_le_div_of_nonneg_left hK hl2 hLa
  have hDb:=div_le_div_of_nonneg_left hK hl2 hLb
  unfold M
  simp only [one_div] at hS ⊢
  rw [mul_div_assoc]
  linarith

/-- A single choice of C gives all physical free-symbol rates for bounded
logarithmic bins and the literal actual retained reciprocal mass. -/
theorem control_free_scalars_eventually {ε C:ℝ} (P:ConstructionParameters ε C)
    (K M:ℝ) (hK:0≤K) (hM:0≤M) :
    ∃ C0:ℝ,0<C0∧∀ᶠ x:ℝ in atTop,
      let D:=⌊x^P.mu⌋₊
      let N:=⌊x^(P.mu/2)⌋₊
      let Cfree:=C0*x^(-P.mu)
      0<D ∧ 0<N ∧ 2/(D:ℝ)≤Cfree ∧
      (∀ p:ℕ,x^P.alpha≤(p:ℝ)→16*(P.h:ℝ)/(p:ℝ)≤Cfree) ∧
      (∀ b:ℕ,(b:ℝ)≤K*(1+Real.log x)→
        (((b+1)^P.h*N:ℕ):ℝ)*Cfree*Real.exp (2*(b:ℝ)/(D:ℝ)+16*(P.h:ℝ)*M)≤1) ∧
      (∀ b:ℕ,(b:ℝ)≤K*(1+Real.log x)→
        x^(P.mu/2)*(2/(D:ℝ))*Real.exp (2*(b:ℝ)/(D:ℝ)+8*(P.h:ℝ)*M)≤1) := by
  let C0:=5+16*(P.h:ℝ)+16*(P.h:ℝ)*M
  have hC0:0<C0:=by unfold C0;positivity
  refine ⟨C0,hC0,?_⟩
  have hRate:=construction_free_rate K C0 hK hC0.le P.h P.mu P.mu_pos
  have hPoly:=construction_polylog_absorb (4*K) (by positivity) 1 P.mu P.mu_pos
  have hma:=P.eta_control.2.2.1
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop P.mu_pos).eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0<P.mu/2 by linarith [P.mu_pos])).eventually_ge_atTop (1:ℝ),
    hRate,hPoly] with x hx hD2 hN1 hRate hPoly
  have hx0:0<x:=by linarith
  let D:=⌊x^P.mu⌋₊
  let N:=⌊x^(P.mu/2)⌋₊
  let Cfree:=C0*x^(-P.mu)
  have hDlo:x^P.mu/2≤(D:ℝ):=by have h:=Nat.lt_floor_add_one (x^P.mu);change x^P.mu<(D:ℝ)+1 at h;linarith
  have hD0:0<(D:ℝ):=by linarith
  have hDpos:0<D:=by exact_mod_cast hD0
  have hNpos:0<N:=Nat.floor_pos.mpr hN1
  have hNhi:(N:ℝ)≤x^(P.mu/2):=Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hInv:x^(-P.mu)=(x^P.mu)⁻¹:=Real.rpow_neg hx0.le _
  have h2 : 2/(D:ℝ)≤4*x^(-P.mu):=by
    rw [hInv,←div_eq_mul_inv]
    apply (div_le_div_iff₀ hD0 (Real.rpow_pos_of_pos hx0 _)).mpr
    nlinarith
  have hCfree0:0≤Cfree:=mul_nonneg hC0.le (Real.rpow_nonneg hx0.le _)
  have hLog0:0≤Real.log x:=Real.log_nonneg hx.le
  have hBase0:1≤1+K*(1+Real.log x):=by linarith [mul_nonneg hK (show 0≤1+Real.log x by linarith)]
  have h2C : 2/(D:ℝ)≤Cfree:=h2.trans (mul_le_mul_of_nonneg_right (by unfold C0;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.h) hM]) (Real.rpow_nonneg hx0.le _))
  have hB : ∀ b:ℕ,(b:ℝ)≤K*(1+Real.log x)→2*(b:ℝ)/(D:ℝ)≤1:=by
    intro b hb
    have he:4*K*(1+Real.log x)≤x^P.mu:=by simpa only [pow_one] using hPoly.le
    apply (div_le_iff₀ hD0).mpr
    rw [one_mul]
    nlinarith only [he,hb,hDlo]
  refine ⟨hDpos,hNpos,h2C,?_ ,?_ ,?_⟩
  · intro p hp
    have hPow:x^P.mu≤x^P.alpha:=Real.rpow_le_rpow_of_exponent_le hx.le hma.le
    have hple:=hPow.trans hp
    change _≤C0*x^(-P.mu)
    rw [hInv]
    rw [←div_eq_mul_inv]
    have hP0:0<(p:ℝ):=(Real.rpow_pos_of_pos hx0 _).trans_le hp
    calc
      _≤16*(P.h:ℝ)/(x^P.mu):=div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx0 _) hple
      _≤_:=div_le_div_of_nonneg_right (by unfold C0;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.h) hM]) (Real.rpow_nonneg hx0.le _)
  · intro b hb
    have hBb: (b:ℝ)+1≤1+K*(1+Real.log x):=by linarith
    have hW : (((b+1)^P.h*N:ℕ):ℝ)≤(1+K*(1+Real.log x))^P.h*x^(P.mu/2):=by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hBb _) hNhi (Nat.cast_nonneg _) (pow_nonneg (by linarith : 0≤1+K*(1+Real.log x)) _)
    have hExp:Real.exp (2*(b:ℝ)/(D:ℝ)+16*(P.h:ℝ)*M)≤Real.exp C0:=Real.exp_le_exp.mpr (by unfold C0;linarith [hB b hb])
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hW hCfree0) hExp (Real.exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0≤1+K*(1+Real.log x)) _) (Real.rpow_nonneg hx0.le _)) hCfree0)).trans ?_
    exact hRate.le
  · intro b hb
    have hExp:Real.exp (2*(b:ℝ)/(D:ℝ)+8*(P.h:ℝ)*M)≤Real.exp C0:=Real.exp_le_exp.mpr (by unfold C0;nlinarith [hB b hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.h) hM])
    have hBase:1≤(1+K*(1+Real.log x))^P.h:=one_le_pow₀ hBase0
    have hW:x^(P.mu/2)≤(1+K*(1+Real.log x))^P.h*x^(P.mu/2):=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hBase (Real.rpow_nonneg hx0.le _)
    refine (mul_le_mul (mul_le_mul hW h2C (div_nonneg (by norm_num) hD0.le) (mul_nonneg (pow_nonneg (by linarith : 0≤1+K*(1+Real.log x)) _) (Real.rpow_nonneg hx0.le _))) hExp (Real.exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg (by linarith : 0≤1+K*(1+Real.log x)) _) (Real.rpow_nonneg hx0.le _)) hCfree0)).trans ?_
    exact hRate.le

end Erdos1189
