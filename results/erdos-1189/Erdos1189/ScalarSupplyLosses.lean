module
public import Erdos1189.ConstructionParameters
public import Erdos1189.SupplySmoothLoss
public import Erdos1189.MainConstructionModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

theorem floor_power_log_lower (a:ℝ) (ha:0<a) :
    ∀ᶠ x:ℕ in atTop,2≤⌊(x:ℝ)^a⌋₊ ∧ (a/2)*Real.log (x:ℝ)≤Real.log (⌊(x:ℝ)^a⌋₊:ℝ) := by
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLog:Tendsto (fun x:ℕ=>Real.log (x:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp hNat
  have hPow:Tendsto (fun x:ℕ=>(x:ℝ)^a) atTop atTop:=(tendsto_rpow_atTop ha).comp hNat
  filter_upwards [hPow.eventually_ge_atTop (4:ℝ),hLog.eventually_ge_atTop (2*Real.log 2/a),eventually_ge_atTop (2:ℕ)] with x hp hL hx
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  let H:=⌊(x:ℝ)^a⌋₊
  have hfloor:=Nat.lt_floor_add_one ((x:ℝ)^a)
  have hlow: (x:ℝ)^a/2≤(H:ℝ):=by change (x:ℝ)^a<(H:ℝ)+1 at hfloor;linarith
  have hH:2≤H:=by exact_mod_cast (show (2:ℝ)≤(H:ℝ) by linarith)
  have hlog:=Real.log_le_log (by positivity : 0<(x:ℝ)^a/2) hlow
  rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (by norm_num),Real.log_rpow hx0] at hlog
  have hh:2*Real.log 2≤Real.log (x:ℝ)*a:=(div_le_iff₀ ha).mp hL
  exact ⟨hH,by linarith⟩

/-- All normalized count and weight losses in the actual finite supply
inequality have room for the availability error. Only the true
retained-bin reciprocal coefficient B is supplied by bin geometry. -/
theorem scalar_supply_losses_eventually (ε C K:ℝ) (he:0<ε) (hC:0≤C) (_hK:0≤K)
    (P:ConstructionParameters ε C) :
    ∀ᶠ x:ℕ in atTop,
      let Y:=⌊(x:ℝ)^P.delta⌋₊
      let H:=⌊(x:ℝ)^P.lam⌋₊
      let Z:=(x:ℝ)^P.alpha
      let A:=∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1)
      2≤Y ∧ 2≤H ∧ 2≤Z ∧ 1≤(x:ℝ)/(1+P.theta)^P.h ∧
      ∀ B:ℝ,0≤B→B≤ -Real.log (1-2*P.eta)+ε/64→
        (x:ℝ)*(B+A/Real.log (H:ℝ))+Real.sqrt (x:ℝ)+
          4*(x:ℝ)/Real.log (x:ℝ)*(Real.log Z+K)+(x:ℝ)-(x:ℝ)/(1+P.theta)^P.h+1≤ε*(x:ℝ)/4 ∧
        cutoffHarmonic x*(B+A/Real.log (H:ℝ))+C*Real.log Z+1+Real.log ((1+P.theta)^P.h)≤ε*Real.log (x:ℝ)/4 := by
  obtain ⟨J,hJ,hSum⟩:=supply_primeLog_cost_bound
  have hNat:Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hLog:Tendsto (fun x:ℕ=>Real.log (x:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp hNat
  have hSq:=Real.tendsto_sqrt_atTop.comp hNat
  have hZ:∀ᶠ x:ℕ in atTop,2≤(x:ℝ)^P.alpha:=((tendsto_rpow_atTop P.alpha_pos).comp hNat).eventually_ge_atTop _
  have hMarginPos:0<(1+P.theta)^P.h:=pow_pos (by linarith [P.theta_pos]) _
  let M:=1+Real.log ((1+P.theta)^P.h)
  have hM:0≤M:=by unfold M;have h:=Real.log_nonneg (one_le_pow₀ (show 1≤1+P.theta by linarith [P.theta_pos]) (n:=P.h));linarith
  filter_upwards [floor_power_log_lower P.delta P.delta_pos,floor_power_log_lower P.lam P.lam_pos,hZ,
    hNat.eventually_ge_atTop ((1+P.theta)^P.h),hNat.eventually_ge_atTop (64/ε),
    hSq.eventually_ge_atTop (64/ε),hLog.eventually_ge_atTop (256*J/(ε*P.lam)),
    hLog.eventually_ge_atTop (256*K/ε),hLog.eventually_ge_atTop (64*M/ε),
    hLog.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)] with x hY hH hZ hMargin hXbig hSqbig hJbig hKbig hMbig hL hx
  let Y:=⌊(x:ℝ)^P.delta⌋₊
  let H:=⌊(x:ℝ)^P.lam⌋₊
  let Z:=(x:ℝ)^P.alpha
  let A:=∑ p∈Nat.primesLE Y,Real.log (p:ℝ)/((p:ℝ)-1)
  let L:=Real.log (x:ℝ)
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hL0:0<L:=by linarith
  have hHY:2≤Y:=hY.1
  have hHH:2≤H:=hH.1
  have hYreal:2≤(x:ℝ)^P.delta:=(show (2:ℝ)≤(Y:ℝ) by exact_mod_cast hHY).trans (Nat.floor_le (Real.rpow_nonneg hx0.le _))
  have hA:A≤2*(P.delta*L+J):=by
    have hh:=hSum ((x:ℝ)^P.delta) hYreal
    rw [Real.log_rpow hx0] at hh
    exact hh
  have hALog : A/Real.log (H:ℝ)≤4*P.delta/P.lam+ε/64:=by
    have hHfloor:P.lam/2*L≤Real.log (H:ℝ):=hH.2
    have hA0:0≤A:=by
      unfold A
      apply Finset.sum_nonneg
      intro p hp
      have hp2:2≤(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      exact div_nonneg (Real.log_natCast_nonneg _) (by linarith)
    have hden:0<P.lam/2*L:=mul_pos (by linarith [P.lam_pos]) hL0
    calc
      _≤A/(P.lam/2*L):=div_le_div_of_nonneg_left hA0 hden hHfloor
      _≤2*(P.delta*L+J)/(P.lam/2*L):=div_le_div_of_nonneg_right hA hden.le
      _=4*P.delta/P.lam+4*J/(P.lam*L):=by field_simp [P.lam_pos.ne',hL0.ne'];ring
      _≤_:=by
        have hJ' : 256*J≤L*(ε*P.lam):=(div_le_iff₀ (mul_pos he P.lam_pos)).mp hJbig
        have he' : 4*J/(P.lam*L)≤ε/64:=by
          apply (div_le_iff₀ (mul_pos P.lam_pos hL0)).mpr
          nlinarith
        linarith
  have hδloss:4*P.delta/P.lam≤ε/250:=by
    apply (div_le_iff₀ P.lam_pos).mpr
    nlinarith [P.delta_loss]
  have hBmax:=P.upper_prime_loss
  have hαloss:4*P.alpha≤ε/250:=by
    have hh : P.alpha*(1000*(C+1))≤ε:=(le_div_iff₀ (by positivity)).mp P.alpha_loss
    nlinarith [mul_nonneg P.alpha_pos.le hC]
  have hCα:C*P.alpha≤ε/1000:=by
    have hh : P.alpha*(1000*(C+1))≤ε:=(le_div_iff₀ (by positivity)).mp P.alpha_loss
    nlinarith [P.alpha_pos.le]
  have hMargin1:1≤(x:ℝ)/(1+P.theta)^P.h:=(le_div_iff₀ hMarginPos).mpr (by simpa only [one_mul] using hMargin)
  refine ⟨hHY,hHH,hZ,hMargin1,?_⟩
  intro B hB hBhi
  have hBA:B+A/Real.log (H:ℝ)≤ε/16:=by linarith
  have hBA0:0≤B+A/Real.log (H:ℝ):=by
    have hA0:0≤A:=by
      unfold A
      apply Finset.sum_nonneg
      intro p hp
      have hp2:2≤(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      exact div_nonneg (Real.log_natCast_nonneg _) (by linarith)
    have hlogH:0<Real.log (H:ℝ):=Real.log_pos (by exact_mod_cast (show 1<H by omega))
    exact add_nonneg hB (div_nonneg hA0 hlogH.le)
  have hSqrt:Real.sqrt (x:ℝ)≤ε*(x:ℝ)/64:=by
    have hs:0<Real.sqrt (x:ℝ):=Real.sqrt_pos.mpr hx0
    have hh:64≤Real.sqrt (x:ℝ)*ε:=(div_le_iff₀ he).mp hSqbig
    nlinarith [mul_le_mul_of_nonneg_right hh hs.le,Real.sq_sqrt hx0.le]
  have h1:1≤ε*(x:ℝ)/64:=by
    have hh:64≤(x:ℝ)*ε:=(div_le_iff₀ he).mp hXbig
    nlinarith
  have hKterm:4*K/L≤ε/64:=by
    have hh:256*K≤L*ε:=(div_le_iff₀ he).mp hKbig
    apply (div_le_iff₀ hL0).mpr
    nlinarith
  have hZlog:Real.log Z=P.alpha*L:=Real.log_rpow hx0 _
  have hSmooth:4*(x:ℝ)/L*(Real.log Z+K)≤(ε/250+ε/64)*(x:ℝ):=by
    rw [hZlog]
    have heq:4*(x:ℝ)/L*(P.alpha*L+K)=(4*P.alpha+4*K/L)*(x:ℝ):=by field_simp [hL0.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (add_le_add hαloss hKterm) hx0.le
  have hMar: (x:ℝ)-(x:ℝ)/(1+P.theta)^P.h≤(ε/1000)*(x:ℝ):=by
    have heq:(x:ℝ)-(x:ℝ)/(1+P.theta)^P.h=(1-1/(1+P.theta)^P.h)*(x:ℝ):=by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right ((margin_fraction_bound P.theta P.theta_pos.le P.h).trans P.theta_loss) hx0.le
  have hHX:cutoffHarmonic x≤2*L:=by
    have hh:cutoffHarmonic x≤1+L:=by simpa only [Nat.floor_natCast] using (cutoffHarmonic_real_bounds (by exact_mod_cast (show 1≤x by omega) : 1≤(x:ℝ))).2
    linarith
  have hMM:M≤ε*L/64:=by
    have hh:64*M≤L*ε:=(div_le_iff₀ he).mp hMbig
    nlinarith
  change _≤ε*(x:ℝ)/4 ∧ _≤ε*L/4
  constructor
  · change (x:ℝ)*(B+A/Real.log (H:ℝ))+Real.sqrt (x:ℝ)+4*(x:ℝ)/L*(Real.log Z+K)+(x:ℝ)-(x:ℝ)/(1+P.theta)^P.h+1≤_
    nlinarith [mul_le_mul_of_nonneg_left hBA hx0.le]
  · change cutoffHarmonic x*(B+A/Real.log (H:ℝ))+C*Real.log Z+1+Real.log ((1+P.theta)^P.h)≤_
    rw [add_assoc]
    change cutoffHarmonic x*(B+A/Real.log (H:ℝ))+C*Real.log Z+M≤_
    rw [hZlog]
    have hMass:cutoffHarmonic x*(B+A/Real.log (H:ℝ))≤2*L*(ε/16):=
      mul_le_mul hHX hBA hBA0 (by positivity)
    have hSm:C*(P.alpha*L)≤(ε/1000)*L:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hCα hL0.le
    calc
      _≤2*L*(ε/16)+(ε/1000)*L+ε*L/64:=add_le_add (add_le_add hMass hSm) hMM
      _≤ε*L/4:=by nlinarith only [mul_nonneg he.le hL0.le]

/-- The available-universe approximation contributes at most ε/4 in
both normalized measures, leaving the genuine supply loss budget. -/
theorem scalar_available_lower_eventually (ε:ℝ) (he:0<ε) : ∀ᶠ x:ℕ in atTop,
    (1-Real.log 2-ε/4)*(x:ℝ)≤((availableModuli x).card:ℝ) ∧
    (3/2-Real.log 2-ε/4)*Real.log (x:ℝ)≤reciprocalMass (availableModuli x) := by
  have hCard:=available_card_ratio.eventually (lt_mem_nhds (show 1-Real.log 2-ε/4<1-Real.log 2 by linarith))
  have hMass:=available_mass_ratio.eventually (lt_mem_nhds (show 3/2-Real.log 2-ε/4<3/2-Real.log 2 by linarith))
  filter_upwards [hCard,hMass,eventually_ge_atTop (2:ℕ)] with x hC hM hx
  have hx0:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have hl:0<Real.log (x:ℝ):=Real.log_pos (by exact_mod_cast (show 1<x by omega))
  exact ⟨((lt_div_iff₀ hx0).mp hC).le,((lt_div_iff₀ hl).mp hM).le⟩

end Erdos1189
