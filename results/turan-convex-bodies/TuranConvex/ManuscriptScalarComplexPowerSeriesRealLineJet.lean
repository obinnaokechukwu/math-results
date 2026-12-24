module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic

open scoped ENNReal Nat
open FormalMultilinearSeries

namespace TuranConvex

public theorem manuscript_scalar_complex_power_series_real_line_jet
    (f : ℂ → ℂ) (c : ℕ → ℂ) (L : ℝ →L[ℝ] ℂ) (r : ℝ≥0∞)
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n (f ∘ L) 0 = (n.factorial : ℂ) * ((L 1)^n * c n) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let pR := p.restrictScalars ℝ
  have h0 : L 0 = 0 := map_zero L
  have hr : HasFPowerSeriesOnBall f pR (L 0) r := by
    rw [h0]
    exact (h.restrictScalars : HasFPowerSeriesOnBall f pR 0 r)
  have hL : HasFPowerSeriesOnBall (f ∘ L) (pR.compContinuousLinearMap L) 0 (r / ‖L‖ₑ) :=
    hr.compContinuousLinearMap
  rw [iteratedDeriv_eq_iteratedFDeriv]
  calc
    _ = n.factorial • (pR.compContinuousLinearMap L n (fun _ => (1 : ℝ))) :=
      (hL.factorial_smul (y := (1 : ℝ)) n).symm
    _ = (n.factorial : ℂ) * ((L 1)^n * c n) := by
      change n.factorial • (p n (fun _ => L 1)) = _
      simp only [p, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul,
        FormalMultilinearSeries.coeff_ofScalars]

end TuranConvex
