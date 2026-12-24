module
public import TuranConvex.ManuscriptLpTwoNormSquare
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open Filter MeasureTheory Set
open scoped Topology

namespace TuranConvex

public theorem manuscript_Lp2_limit_zero_on_eventually_zero_set
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (S : Set X)
    (u : Lp ℂ 2 μ) (v : ℕ → Lp ℂ 2 μ)
    (hz : ∀ᶠ n in atTop, v n =ᵐ[μ.restrict S] (fun _ : X => (0 : ℂ)))
    (ht : Tendsto (fun n => ‖u - v n‖^2) atTop (𝓝 (0 : ℝ))) :
    u =ᵐ[μ.restrict S] (fun _ : X => (0 : ℂ)) := by
  have hUi : Integrable (fun x => ‖u x‖^2) μ :=
    MemLp.integrable_norm_pow (p := (2 : ℕ)) (Lp.memLp u) (by decide)
  have hUn : 0 ≤ᵐ[μ.restrict S] (fun x => ‖u x‖^2) :=
    ae_of_all _ fun x => sq_nonneg _
  have Hle : (∫ x in S, ‖u x‖^2 ∂μ) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [hz] with n hn
    have hsub : (fun x : X => (u - v n) x) =ᵐ[μ.restrict S]
        (fun x : X => u x - v n x) :=
      ae_mono (Measure.restrict_le_self (μ := μ) (s := S)) (Lp.coeFn_sub u (v n))
    have hEq : (fun x : X => ‖u x‖^2) =ᵐ[μ.restrict S]
        (fun x : X => ‖(u - v n) x‖^2) := by
      filter_upwards [hsub, hn] with x hx hk
      change (u - v n) x = u x - v n x at hx
      change v n x = 0 at hk
      rw [hx, hk, sub_zero]
    have hW : Integrable (fun x : X => ‖(u - v n) x‖^2) μ :=
      MemLp.integrable_norm_pow (p := (2 : ℕ)) (Lp.memLp (u - v n)) (by decide)
    calc
      _ = ∫ x in S, ‖(u - v n) x‖^2 ∂μ := integral_congr_ae hEq
      _ ≤ ∫ x, ‖(u - v n) x‖^2 ∂μ :=
        setIntegral_le_integral hW (ae_of_all _ fun x => sq_nonneg _)
      _ = _ := (manuscript_Lp2_norm_sq_eq_integral (u - v n)).symm
  have Hzero : (∫ x in S, ‖u x‖^2 ∂μ) = 0 :=
    le_antisymm Hle (integral_nonneg_of_ae hUn)
  have Ha := (integral_eq_zero_iff_of_nonneg_ae hUn hUi.integrableOn).mp Hzero
  filter_upwards [Ha] with x hx
  change ‖u x‖^2 = 0 at hx
  exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hx))

end TuranConvex
