module
public import Erdos1189.TableOverhead
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators Topology

/-- Uniform room for the actual type-copy multiplicities.
The polynomial in the bin count is absorbed by the
strict exponent gap μ−lam. -/
theorem type_copy_room_eventually (K lam μ:ℝ) (h:ℕ)
    (hK:0≤K) (hlam:0<lam) (hGap:lam<μ) :
    ∀ᶠ z:ℝ in atTop,∀ (n H:ℕ),
      (n:ℝ)≤K*Real.log z→H≤⌊z^lam⌋₊→
      (n+1)^h*H+2≤⌊z^μ⌋₊ := by
  let e:ℝ:=(μ-lam)/((h:ℝ)+1)
  let C:ℝ:=K/e+1
  have hden:0<(h:ℝ)+1:=by positivity
  have he:0<e:=div_pos (sub_pos.mpr hGap) hden
  have hC:0<C:=by dsimp [C];positivity
  have hEq:e*((h:ℝ)+1)=μ-lam:=by
    dsimp [e]
    exact div_mul_cancel₀ _ hden.ne'
  have hExp:e*(h:ℝ)+lam+e=μ:=by linarith only [hEq]
  have hR:∀ᶠ z:ℝ in atTop,2*C^h≤z^e:=
    (tendsto_rpow_atTop he).eventually_ge_atTop _
  have hM:∀ᶠ z:ℝ in atTop,4≤z^μ:=
    (tendsto_rpow_atTop (hlam.trans hGap)).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hR,hM] with z hz hR hM
  intro n H hn hH
  have hz0:0<z:=by linarith
  have hze:1≤z^e:=Real.one_le_rpow hz.le he.le
  have hlog:=Real.log_le_rpow_div hz0.le he
  have hN:(n:ℝ)+1≤C*z^e:=by
    have h1:=hn.trans (mul_le_mul_of_nonneg_left hlog hK)
    have heq:K*(z^e/e)=(K/e)*z^e:=by ring
    rw [heq] at h1
    dsimp [C]
    linarith only [h1,hze]
  have hHreal:(H:ℝ)≤z^lam:=
    (show (H:ℝ)≤(⌊z^lam⌋₊:ℝ) by exact_mod_cast hH).trans
      (Nat.floor_le (Real.rpow_nonneg hz0.le _))
  have hP:(((n:ℝ)+1)^h)*(H:ℝ)≤C^h*z^(e*(h:ℝ)+lam):=calc
    _ ≤ (C*z^e)^h*z^lam:=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hN _) hHreal
        (Nat.cast_nonneg _) (by positivity)
    _ = _ :=by rw [mul_pow,←Real.rpow_mul_natCast hz0.le, mul_assoc,←Real.rpow_add hz0]
  have h2:2*(C^h*z^(e*(h:ℝ)+lam))≤z^μ:=calc
    _=(2*C^h)*z^(e*(h:ℝ)+lam):=by ring
    _ ≤ z^e*z^(e*(h:ℝ)+lam):=mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ :=by rw [←Real.rpow_add hz0];congr 1;linarith only [hExp]
  apply Nat.le_floor
  push_cast
  linarith only [hP,h2,hM]

/-- Actual switch room, for any allowed physical multiplicities. -/
theorem construction_switch_room_eventually (K lam μ:ℝ) (h:ℕ)
    (hK:0≤K) (hlam:0<lam) (hGap:lam<μ) :
    ∀ᶠ z:ℝ in atTop,∀ (n H:ℕ),
      (n:ℝ)≤K*Real.log z→H≤⌊z^lam⌋₊→
      ∀ W:ℕ,W≤(n+1)^h*H→W+1<⌊z^μ⌋₊ := by
  filter_upwards [type_copy_room_eventually K lam μ h hK hlam hGap] with z hz
  intro n H hn hH W hW
  exact lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.add_le_add_right hW 2).trans (hz n H hn hH))

end Erdos1189
