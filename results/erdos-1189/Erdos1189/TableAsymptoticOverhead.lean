module
public import Erdos1189.TableOverhead
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- Actual six scalar charges bounding the base and control table
are uniformly sublinear. The terms are root, code, switch,
code-prime, switch-prime and base powers respectively. -/
theorem table_overhead_scalar_eventually (δ η μ K ε:ℝ) (h:ℕ)
    (hδ:0<δ) (hη:0<η) (hηsmall:η<1/20)
    (hδsmall:3*δ<η/3) (hμsmall:μ<η/2)
    (hK:0≤K) (hε:0<ε) :
    ∀ᶠ z:ℝ in atTop,
      z^(3*δ)+(K*Real.log z)*(h:ℝ)*z^(3*δ)+
        (K*Real.log z)*z^(1/2-η/3)+z^(1/2-η)*z^(1/2-η)+
        (K*Real.log z)*z^μ*z^(1/2-η)+z^δ*z^δ < ε*z := by
  let C:ℝ:=3+10*K*(h:ℝ)+20*K
  have hC:0<C:=by dsimp [C];positivity
  have hr:∀ᶠ z:ℝ in atTop,C/ε<z^η:=
    (tendsto_rpow_atTop hη).eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hr] with z hz hr
  have hz0:0<z:=by linarith
  have hlog0:0≤Real.log z:=(Real.log_pos hz).le
  have hlog:Real.log z≤10*z^(1/10:ℝ):=by
    have ht:=Real.log_le_rpow_div hz0.le (by norm_num:0<(1/10:ℝ))
    convert ht using 1; ring
  have hcmp (a:ℝ) (ha:a≤1-η):z^a≤z^(1-η):=
    Real.rpow_le_rpow_of_exponent_le hz.le ha
  have h1:z^(3*δ)≤z^(1-η):=hcmp _ (by linarith)
  have h2:(K*Real.log z)*(h:ℝ)*z^(3*δ)≤(10*K*(h:ℝ))*z^(1-η):=calc
    _ ≤ (K*(10*z^(1/10:ℝ)))*(h:ℝ)*z^(3*δ):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hK) (Nat.cast_nonneg _)) (by positivity)
    _ = (10*K*(h:ℝ))*(z^(1/10:ℝ)*z^(3*δ)):=by ring
    _ = (10*K*(h:ℝ))*z^(1/10+3*δ):=by rw [←Real.rpow_add hz0]
    _ ≤ _ :=mul_le_mul_of_nonneg_left (hcmp _ (by linarith)) (by positivity)
  have h3:(K*Real.log z)*z^(1/2-η/3)≤(10*K)*z^(1-η):=calc
    _ ≤ (K*(10*z^(1/10:ℝ)))*z^(1/2-η/3):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK) (by positivity)
    _ = (10*K)*(z^(1/10:ℝ)*z^(1/2-η/3)):=by ring
    _ = (10*K)*z^(1/10+(1/2-η/3)):=by rw [←Real.rpow_add hz0]
    _ ≤ _ :=mul_le_mul_of_nonneg_left (hcmp _ (by linarith)) (by positivity)
  have h4:z^(1/2-η)*z^(1/2-η)≤z^(1-η):=by
    rw [←Real.rpow_add hz0]
    exact hcmp _ (by linarith)
  have h5:(K*Real.log z)*z^μ*z^(1/2-η)≤(10*K)*z^(1-η):=calc
    _ ≤ (K*(10*z^(1/10:ℝ)))*z^μ*z^(1/2-η):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog hK) (by positivity)) (by positivity)
    _ = (10*K)*((z^(1/10:ℝ)*z^μ)*z^(1/2-η)):=by ring
    _ = (10*K)*z^(1/10+μ+(1/2-η)):=by rw [←Real.rpow_add hz0,←Real.rpow_add hz0]
    _ ≤ _ :=mul_le_mul_of_nonneg_left (hcmp _ (by linarith)) (by positivity)
  have h6:z^δ*z^δ≤z^(1-η):=by rw [←Real.rpow_add hz0];exact hcmp _ (by linarith)
  have ht:C*z^(1-η)<ε*z:=calc
    _ < (ε*z^η)*z^(1-η):=mul_lt_mul_of_pos_right
      (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hr) (by positivity)
    _ = ε*z:=by rw [mul_assoc,←Real.rpow_add hz0];congr 1;convert Real.rpow_one z using 1; ring
  dsimp [C] at ht
  linarith only [h1,h2,h3,h4,h5,h6,ht]

end Erdos1189
