module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TuranConvex.ManuscriptIndependentFinCoordinatesPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_finite_sample_positive_kernel_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hKm : StronglyMeasurable K) (M D : ℝ)
    (hKbound : ∀ x, ‖K x‖ ≤ M) (hDiag : ∀ x, K (x,x) = D)
    (hPos : ∀ (n : ℕ) (x : Fin n → X), 0 ≤ ∑ i : Fin n, ∑ j : Fin n, K (x i,x j)) :
    0 ≤ ∫ x, K x ∂(μ.prod μ) := by
  let J := ∫ x, K x ∂(μ.prod μ)
  have hFinite (n : ℕ) : 0 ≤ D + (n : ℝ)*J := by
    let σ := Measure.pi (fun _ : Fin (n+1) => μ)
    have hTerm (i j : Fin (n+1)) :
        Integrable (fun x : Fin (n+1) → X => K (x i,x j)) σ := by
      have hm : Measurable (fun x : Fin (n+1) → X => (x i,x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hmK : StronglyMeasurable (fun x : Fin (n+1) → X => K (x i,x j)) :=
        hKm.comp_measurable hm
      exact (integrable_const (μ := σ) M).mono' hmK.aestronglyMeasurable
        (ae_of_all σ (fun x => hKbound (x i,x j)))
    have hValue (i j : Fin (n+1)) :
        (∫ x : Fin (n+1) → X, K (x i,x j) ∂σ) = if i=j then D else J := by
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left rfl]
        have H : (fun x : Fin (n+1) → X => K (x i,x i)) = fun _ => D := funext fun x => hDiag (x i)
        rw [H,integral_const]
        simp
      · rw [ite_eq_right hij]
        have hp := manuscript_independent_fin_coordinates_pair μ n i j hij
        have H := integral_map_of_stronglyMeasurable (μ := σ) hp.measurable hKm
        rw [hp.map_eq] at H
        exact H.symm
    have hFub : (∫ x : Fin (n+1) → X, ∑ i : Fin (n+1), ∑ j : Fin (n+1), K (x i,x j) ∂σ) =
        ∑ i : Fin (n+1), ∑ j : Fin (n+1), (if i=j then D else J) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hTerm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hTerm i j)]
      exact Finset.sum_congr rfl (fun j _ => hValue i j)
    have hInner (i : Fin (n+1)) : (∑ j : Fin (n+1), (if i=j then D else J)) = D+(n : ℝ)*J := by
      have H (j : Fin (n+1)) : (if i=j then D else J) = (if i=j then D-J else 0)+J := by
        by_cases e : i=j
        · simp only [ite_eq_left e,sub_add_cancel]
        · simp only [ite_eq_right e,zero_add]
      have hDiagSum : (∑ j : Fin (n+1), if i=j then D-J else 0) = D-J :=
        Finset.sum_ite_eq_of_mem (Finset.univ : Finset (Fin (n+1))) i (fun _ => D-J)
          (Finset.mem_univ i)
      simp only [H,Finset.sum_add_distrib,hDiagSum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      ring
    have hNon : 0 ≤ ∫ x : Fin (n+1) → X, ∑ i : Fin (n+1), ∑ j : Fin (n+1),
        K (x i,x j) ∂σ := by
      exact integral_nonneg (fun x => hPos (n+1) x)
    rw [hFub] at hNon
    simp only [hInner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hNon
    exact nonneg_of_mul_nonneg_right hNon (by positivity : 0 < (↑(n+1) : ℝ))
  change 0 ≤ J
  by_contra hn
  have hN : 0 < -J := neg_pos.mpr (lt_of_not_ge hn)
  obtain ⟨n,hn⟩ := exists_nat_gt (D/(-J))
  have h := (div_lt_iff₀ hN).1 hn
  nlinarith only [h,hFinite n]

end TuranConvex
