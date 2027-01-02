module
public import Erdos1189.ControlScalarRates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- The actual finite moment majorant is bounded by a fixed constant
times a fixed logarithmic power times x^(mλ). Its union probability
is strictly below x^-4 for the explicit fixed integer moment m. -/
theorem control_moment_scalar_bounds {ε C:ℝ} (P:ConstructionParameters ε C)
    (K M:ℝ) (hK:0≤K) (hM:0≤M) :
    ∃ C0:ℝ,0≤C0∧∀ᶠ x:ℝ in atTop,
      let H:=C0*(1+Real.log x)^(2*(P.moment*P.h))*x^((P.moment:ℝ)*P.lam)
      let L:=x^(P.mu/2)
      let N:=⌊L⌋₊
      0<L ∧ 0<N ∧ 0≤H ∧ x*H/L^P.moment<x⁻¹^4 ∧ x*H/(N:ℝ)^P.moment<x⁻¹^4 ∧
      ∀ n tags:ℕ,(n:ℝ)≤K*(1+Real.log x)→
        tags≤(n+1)^P.h*⌊x^P.lam⌋₊→
        (tags:ℝ)^P.moment*
          (((P.moment*P.h+1:ℕ):ℝ)+(1+8*(P.h:ℝ)*M+(n:ℝ)))^(P.moment*P.h)≤H := by
  let h:=P.h
  let m:=P.moment
  let C1:=((m*h+1:ℕ):ℝ)+1+8*(h:ℝ)*M+K
  let C0:ℝ:=(K+1)^(m*h)*C1^(m*h)
  have hC1:0≤C1:=by unfold C1;positivity
  have hC0:0≤C0:=by unfold C0;positivity
  refine ⟨C0,hC0,?_⟩
  have hRate:=construction_exception_rate C0 hC0 (2*(m*h)) m P.mu P.lam P.moment_gap
  have hRateN:=construction_exception_rate ((2:ℝ)^m*C0) (by positivity) (2*(m*h)) m P.mu P.lam P.moment_gap
  filter_upwards [eventually_gt_atTop (1:ℝ),hRate,hRateN,(tendsto_rpow_atTop (show 0<P.mu/2 by linarith [P.mu_pos])).eventually_ge_atTop (2:ℝ)] with x hx hRate hRateN hL2
  have hx0:0<x:=by linarith
  let Lg:=1+Real.log x
  have hLg:1≤Lg:=by unfold Lg;linarith [Real.log_nonneg hx.le]
  have hLg0:0≤Lg:=by linarith
  have hLpos:0<x^(P.mu/2):=Real.rpow_pos_of_pos hx0 _
  have hHpos:0≤C0*Lg^(2*(m*h))*x^((m:ℝ)*P.lam):=by positivity
  have hEq:x^(-4:ℝ)=x⁻¹^4:=by
    rw [show (-4:ℝ)=-(4:ℝ) by norm_num,Real.rpow_neg hx0.le,inv_pow]
    exact congrArg (fun y:ℝ=>y⁻¹) (Real.rpow_natCast x (4:ℕ))
  rw [hEq] at hRate hRateN
  let L:=x^(P.mu/2)
  let N:=⌊L⌋₊
  have hNlo:L/2≤(N:ℝ):=by
    have hfloor:=Nat.lt_floor_add_one L
    change L<(N:ℝ)+1 at hfloor
    change 2≤L at hL2
    linarith
  have hNpos:0<N:=by
    have h:0<(N:ℝ):=(show 0<L/2 by positivity).trans_le hNlo
    exact_mod_cast h
  let H:=C0*Lg^(2*(m*h))*x^((m:ℝ)*P.lam)
  have hNd:0<(N:ℝ)^m:=pow_pos (by exact_mod_cast hNpos) _
  have hLd:0<L^m:=pow_pos hLpos _
  have hBound : x*H/(N:ℝ)^m≤x*(((2:ℝ)^m*C0)*Lg^(2*(m*h))*x^((m:ℝ)*P.lam))/L^m:=by
    have hLtoN:L≤2*(N:ℝ):=by linarith
    have hp:=pow_le_pow_left₀ hLpos.le hLtoN m
    rw [mul_pow] at hp
    apply (div_le_div_iff₀ hNd hLd).mpr
    have hh:=mul_le_mul_of_nonneg_left hp (mul_nonneg hx0.le hHpos)
    unfold H at hh ⊢
    nlinarith only [hh]
  have hNRate:x*H/(N:ℝ)^m<x⁻¹^4:=hBound.trans_lt hRateN
  refine ⟨hLpos,hNpos,hHpos,hRate,hNRate,?_⟩
  intro n tags hn htags
  have hTagR : (tags:ℝ)≤((n:ℝ)+1)^h*(⌊x^P.lam⌋₊:ℝ):=by exact_mod_cast htags
  have hN:(n:ℝ)+1≤(K+1)*Lg:=by
    change (n:ℝ)≤K*Lg at hn
    nlinarith
  have hTag:(tags:ℝ)≤((K+1)^h*Lg^h)*x^P.lam:=by
    have hh:=pow_le_pow_left₀ (show 0≤(n:ℝ)+1 by positivity) hN h
    rw [mul_pow] at hh
    exact hTagR.trans (mul_le_mul hh (Nat.floor_le (Real.rpow_nonneg hx0.le _)) (Nat.cast_nonneg _) (by positivity))
  have hTerm:((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*M+(n:ℝ))≤C1*Lg:=by
    unfold C1
    have hh:0≤((m*h+1:ℕ):ℝ)+1+8*(h:ℝ)*M:=by positivity
    change (n:ℝ)≤K*Lg at hn
    nlinarith only [hn,mul_nonneg hh (sub_nonneg.mpr hLg)]
  have hTerm0:0≤((m*h+1:ℕ):ℝ)+(1+8*(h:ℝ)*M+(n:ℝ)):=by positivity
  calc
    _≤(((K+1)^h*Lg^h)*x^P.lam)^m*(C1*Lg)^(m*h):=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hTag _) (pow_le_pow_left₀ hTerm0 hTerm _)
        (pow_nonneg hTerm0 _) (by positivity)
    _=C0*Lg^(2*(m*h))*x^((m:ℝ)*P.lam):=by
      have he:(x^P.lam)^m=x^((m:ℝ)*P.lam):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le,mul_comm P.lam]
      rw [mul_pow,mul_pow,mul_pow,he,←pow_mul,←pow_mul]
      unfold C0
      rw [Nat.mul_comm h m]
      rw [show 2*(m*h)=m*h+m*h by omega,pow_add]
      ring

end Erdos1189
