module
public import Erdos1189.TableAsymptoticOverhead
public import Erdos1189.TableAsymptoticRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- Actual table overhead and base adjustment rows, uniformly
for every choice of the pattern multiplicities and its Wstar.
All prime-count charging is by the actual injected roster. -/
theorem physical_control_overhead_eventually (δ η μ K ε:ℝ) (h:ℕ)
    (hδ:0<δ) (hη:0<η) (hηsmall:η<1/20)
    (hδsmall:3*δ<η/3) (hμsmall:μ<η/2)
    (hK:0≤K) (hε:0<ε) :
    ∀ᶠ z:ℝ in atTop,∀ (n b r Y Smax Tmax Pmax D m:ℕ),
      (n:ℝ)≤K*Real.log z→b≤n→(r:ℝ)≤z^(3*δ)→
      (Y:ℝ)≤z^δ→(Smax:ℝ)≤z^(3*δ)→
      (Tmax:ℝ)≤z^(1/2-η/3)→(Pmax:ℝ)≤z^(1/2-η)→
      (D:ℝ)≤z^μ→
      m≤r+n*h*Smax+b*Tmax+Pmax*Pmax+b*D*Pmax+Y*Y→
      (m:ℝ)<ε*z := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    table_overhead_scalar_eventually δ η μ K ε h hδ hη hηsmall hδsmall hμsmall hK hε] with z hz hR
  intro n b r Y Smax Tmax Pmax D m hn hb hr hY hS hT hP hD hm
  have hz0:0<z:=by linarith
  have hb':(b:ℝ)≤K*Real.log z:=(by exact_mod_cast hb : (b:ℝ)≤(n:ℝ)).trans hn
  have hlog:0≤K*Real.log z:=mul_nonneg hK (Real.log_pos hz).le
  have h11:(n:ℝ)*(h:ℝ)*Smax≤(K*Real.log z)*(h:ℝ)*z^(3*δ):=
    mul_le_mul (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)) hS
      (Nat.cast_nonneg _) (mul_nonneg hlog (Nat.cast_nonneg _))
  have h12:(b:ℝ)*Tmax≤(K*Real.log z)*z^(1/2-η/3):=
    mul_le_mul hb' hT (Nat.cast_nonneg _) hlog
  have h13:(Pmax:ℝ)*Pmax≤z^(1/2-η)*z^(1/2-η):=
    mul_le_mul hP hP (Nat.cast_nonneg _) (by positivity)
  have h14:(b:ℝ)*D*Pmax≤(K*Real.log z)*z^μ*z^(1/2-η):=
    mul_le_mul (mul_le_mul hb' hD (Nat.cast_nonneg _) hlog) hP
      (Nat.cast_nonneg _) (by positivity)
  have h15:(Y:ℝ)*Y≤z^δ*z^δ:=
    mul_le_mul hY hY (Nat.cast_nonneg _) (by positivity)
  have hm':(m:ℝ)≤(r:ℝ)+(n:ℝ)*h*Smax+(b:ℝ)*Tmax+
      (Pmax:ℝ)*Pmax+(b:ℝ)*D*Pmax+(Y:ℝ)*Y:=by exact_mod_cast hm
  linarith only [hm',hr,h11,h12,h13,h14,h15,hR]

end Erdos1189
