module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_step_cell_norm_square
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Set ℝ) (a : ι → ℂ)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) (x : ℝ) :
    ‖∑ i ∈ I, (S i).indicator (fun _ => a i) x‖ ^ 2 =
      ∑ i ∈ I, (S i).indicator (fun _ => ‖a i‖ ^ 2) x := by
  classical
  by_cases hx : ∃ j ∈ I, x ∈ S j
  · obtain ⟨j,hj,hxj⟩ := hx
    have H (i : ι) (hi : i ∈ I) (hne : i ≠ j) : x ∉ S i :=
      fun hxi => Set.disjoint_left.mp (hD i hi j hj hne) hxi hxj
    have H₁ : (∑ i ∈ I, (S i).indicator (fun _ => a i) x) = a j := by
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hxj _
      · exact fun i hi hij => Set.indicator_of_notMem (H i hi hij) _
      · exact fun hn => False.elim (hn hj)
    have H₂ : (∑ i ∈ I, (S i).indicator (fun _ => ‖a i‖ ^ 2) x) = ‖a j‖ ^ 2 := by
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hxj _
      · exact fun i hi hij => Set.indicator_of_notMem (H i hi hij) _
      · exact fun hn => False.elim (hn hj)
    rw [H₁,H₂]
  · have H (i : ι) (hi : i ∈ I) : x ∉ S i := fun hxi => hx ⟨i,hi,hxi⟩
    have H₁ : (∑ i ∈ I, (S i).indicator (fun _ => a i) x) = 0 :=
      Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (H i hi) _)
    have H₂ : (∑ i ∈ I, (S i).indicator (fun _ => ‖a i‖ ^ 2) x) = 0 :=
      Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (H i hi) _)
    rw [H₁,H₂,norm_zero,zero_pow (by decide)]

public theorem manuscript_step_cell_integral_norm_square
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (S : ι → Set ℝ) (a : ι → ℂ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hFin : ∀ i ∈ I, volume (S i) ≠ ⊤)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j)) :
    (∫ x : ℝ, ‖∑ i ∈ I, (S i).indicator (fun _ => a i) x‖ ^ 2) =
      ∑ i ∈ I, volume.real (S i) * ‖a i‖ ^ 2 := by
  have HI (i : ι) (hi : i ∈ I) :
      Integrable ((S i).indicator (fun _ => ‖a i‖ ^ 2)) := by
    exact (integrable_indicator_iff (hS i hi)).2 (integrableOn_const (hFin i hi))
  calc
    _ = ∫ x : ℝ, ∑ i ∈ I, (S i).indicator (fun _ => ‖a i‖ ^ 2) x :=
      integral_congr_ae (ae_of_all _ (manuscript_step_cell_norm_square I S a hD))
    _ = ∑ i ∈ I, ∫ x : ℝ, (S i).indicator (fun _ => ‖a i‖ ^ 2) x :=
      integral_finsetSum I HI
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [smul_eq_mul] using (integral_indicator_const (‖a i‖ ^ 2) (hS i hi))

end TuranConvex
