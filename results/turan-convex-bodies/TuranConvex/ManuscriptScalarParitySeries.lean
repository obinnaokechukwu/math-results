module
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

open Filter
open scoped ENNReal NNReal Topology
open FormalMultilinearSeries

namespace TuranConvex

/-- Parity forces the forbidden scalar coefficients to vanish. The actual
one-dimensional Fourier series is to be supplied by its own theorem. -/
public theorem manuscript_scalar_series_parity_coefficients
    (f : ℂ → ℂ) (c : ℕ → ℂ) (e : ℂ)
    (hf : HasFPowerSeriesAt f (ofScalars ℂ c) 0)
    (he : ∀ z, f (-z) = e * f z) :
    ∀ n : ℕ, (-1:ℂ)^n * c n = e * c n := by
  let N : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ
  have h0 : N 0 = 0 := N.map_zero
  have hn : HasFPowerSeriesAt (f ∘ N)
      ((ofScalars ℂ c).compContinuousLinearMap N) (0:ℂ) :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := N) (x := (0:ℂ)) (by rw [h0]; exact hf)
  have hscale : HasFPowerSeriesAt (e • f) (e • ofScalars ℂ c) 0 := hf.const_smul
  have hfun : (f ∘ N) =ᶠ[𝓝 (0:ℂ)] e • f :=
    Eventually.of_forall (fun z => he z)
  have heq := hn.eq_formalMultilinearSeries_of_eventually hscale hfun
  rw [show N = -ContinuousLinearMap.id ℂ ℂ from rfl, ofScalars_comp_neg_id,
    ← ofScalars_smul] at heq
  have hcoeff := ofScalars_series_injective ℂ ℂ heq
  intro n
  exact congrFun hcoeff n

/-- The actual forbidden odd/even coefficient vanishing for the two parity cases. -/
public theorem manuscript_scalar_series_forbidden_coefficients
    (f : ℂ → ℂ) (c : ℕ → ℂ) (hf : HasFPowerSeriesAt f (ofScalars ℂ c) 0) :
    ((∀ z, f (-z) = f z) → ∀ n, c (2*n+1) = 0) ∧
    ((∀ z, f (-z) = -f z) → ∀ n, c (2*n) = 0) := by
  constructor
  · intro he n
    have hh := manuscript_scalar_series_parity_coefficients f c 1 hf
      (fun z => (he z).trans (one_mul (f z)).symm) (2*n+1)
    have hneg : -c (2*n+1) = c (2*n+1) := by
      simpa [pow_add, pow_mul] using hh
    exact (neg_eq_self.mp hneg)
  · intro ho n
    have hh := manuscript_scalar_series_parity_coefficients f c (-1) hf
      (fun z => (ho z).trans (neg_one_mul (f z)).symm) (2*n)
    have hneg : -c (2*n) = c (2*n) := by
      simpa [pow_mul] using hh.symm
    exact (neg_eq_self.mp hneg)

/-- Even and odd reindexings of a global scalar series still have infinite
radius. The direct majorant at max(1,r) does not divide by r or by a coefficient. -/
public theorem manuscript_scalar_series_reindex_radius_top
    (c : ℕ → ℂ) (hc : (ofScalars ℂ c).radius = ⊤) (k : ℕ) :
    (ofScalars ℂ (fun n => c (2*n+k))).radius = ⊤ := by
  apply (radius_eq_top_iff_summable_norm _).2
  intro r
  let R : ℝ≥0 := max 1 r
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (le_max_left (1:ℝ≥0) r)
  have hrR : (r:ℝ) ≤ R := by exact_mod_cast (le_max_right (1:ℝ≥0) r)
  have hh := (radius_eq_top_iff_summable_norm (ofScalars ℂ c)).1 hc R
  have hi : Function.Injective (fun n : ℕ => 2*n+k) := by
    intro a b hab
    change 2*a+k = 2*b+k at hab
    omega
  have hsub := hh.comp_injective hi
  have hpos (n : ℕ) : 0 ≤ ‖ofScalars ℂ (fun j => c (2*j+k)) n‖ * (r:ℝ)^n :=
    mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  refine Summable.of_nonneg_of_le hpos (fun n => ?_) hsub
  simp only [Function.comp_apply, ofScalars_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ r.coe_nonneg hrR n).trans
    (pow_le_pow_right₀ hR (by omega))

/-- On the real or complex slice the parity-reindexed sum has the exact
root-independent factorization. The odd statement is multiplication
by w, so it also specifies the unsingularized identity at zero. -/
public theorem manuscript_scalar_series_parity_reindex
    (c : ℕ → ℂ) (hc : (ofScalars ℂ c).radius = ⊤) (w : ℂ) :
    ((∀ n, c (2*n+1) = 0) →
      ofScalarsSum c w = ofScalarsSum (fun n => c (2*n)) (w^2)) ∧
    ((∀ n, c (2*n) = 0) →
      ofScalarsSum c w = w * ofScalarsSum (fun n => c (2*n+1)) (w^2)) := by
  let f (n : ℕ) := c n * w^n
  have hmem : w ∈ Metric.eball (0:ℂ) (ofScalars ℂ c).radius := by
    rw [hc, Metric.eball_top]
    exact Set.mem_univ _
  have hh : Summable f := by
    simpa only [ofScalars_apply_eq, smul_eq_mul] using (ofScalars ℂ c).summable hmem
  have heinj : Function.Injective (fun n : ℕ => 2*n) := by
    intro a b h
    change 2*a = 2*b at h
    omega
  have hoinj : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro a b h
    change 2*a+1 = 2*b+1 at h
    omega
  have hsplit := tsum_even_add_odd (hh.comp_injective heinj) (hh.comp_injective hoinj)
  have heval : (∑' n, f (2*n)) = ofScalarsSum (fun n => c (2*n)) (w^2) := by
    rw [ofScalars_sum_eq]
    exact tsum_congr fun n => by simp only [f, smul_eq_mul, pow_mul]
  have hoval : (∑' n, f (2*n+1)) = w * ofScalarsSum (fun n => c (2*n+1)) (w^2) := by
    rw [ofScalars_sum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => by
      change c (2*n+1) * w^(2*n+1) = w * (c (2*n+1) * (w^2)^n)
      rw [pow_add w (2*n) 1, pow_one, pow_mul w 2 n]
      ac_rfl
  have hsum : (∑' n, f n) = ofScalarsSum c w := by
    rw [ofScalars_sum_eq]
    exact tsum_congr fun n => (smul_eq_mul (c n) (w^n)).symm
  constructor
  · intro hz
    have hzero : (∑' n, f (2*n+1)) = 0 := by simp [f,hz]
    rw [hzero, add_zero, heval, hsum] at hsplit
    exact hsplit.symm
  · intro hz
    have hzero : (∑' n, f (2*n)) = 0 := by simp [f,hz]
    rw [hzero, zero_add, hoval, hsum] at hsplit
    exact hsplit.symm

end TuranConvex
