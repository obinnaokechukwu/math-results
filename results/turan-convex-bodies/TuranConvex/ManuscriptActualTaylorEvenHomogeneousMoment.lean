module
public import TuranConvex.ManuscriptActualTaylorEvenMomentTarget
public import TuranConvex.ManuscriptActualEvenWordDirectionalMomentIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped BigOperators

namespace TuranConvex

public theorem manuscript_actual_Taylor_target_integral_eq_homogeneous_diagonal
    {d n N : ℕ} (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (he : n % 2 = 0)
    (e : EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (hV : Continuous V) (hVC : HasCompactSupport V)
    (hm : ∀ α : ManuscriptEvenMultiIndex d N,
      (∫ x, V x * manuscript_even_coordinate_monomial α x) =
        manuscriptActualTaylorEvenMomentTarget p α) :
    (∫ x, V x * (inner ℝ e x)^n) =
      ((-1 : ℝ)^(n / 2) * (n.factorial : ℝ)) * ((p n) (fun _ => e)).re := by
  classical
  let W := Fin n → Fin d
  let I := ManuscriptTaylorBox d N
  let L : W → I := manuscriptTaylorSlotIndex hn
  let G : W → ManuscriptEvenMultiIndex d N := manuscriptActualTaylorEvenSlot hn he
  let J : I → ℝ := manuscriptTaylorHomCoeff (p n) hn
  let Y : I → ℝ := fun α => manuscriptTaylorMonomial α e
  let S : I → Finset W := fun α => Finset.univ.filter (fun w => L w = α)
  let T : I → ℝ := fun α => J α / ((S α).card : ℝ)
  let c : ℝ := (-1 : ℝ)^(n / 2) * (n.factorial : ℝ)
  have hg (s : W) : (G s).val = L s :=
    manuscript_actual_Taylor_even_slot_val hn he s
  have hLabel (s : W) (i : Fin d) :
      ((G s).val i : ℕ) = ((Finset.univ : Finset (Fin n)).filter
        (fun j => s j = i)).card := by
    rw [hg]
    exact manuscript_taylor_slot_index_val hn s i
  have hWord (s : W) : (∏ j : Fin n, e.ofLp (s j)) = Y (L s) := by
    have H := manuscript_word_product_eq_even_monomial s (G s) (hLabel s) e
    change _ = ∏ i : Fin d, (e.ofLp i)^((G s).val i).val at H
    rw [hg] at H
    exact H
  have hTarget (s : W) :
      manuscriptActualTaylorEvenMomentTarget p (G s) = c * T (L s) := by
    rw [manuscript_actual_Taylor_even_target_at_degree p (G s) hn
      (manuscript_actual_Taylor_even_slot_degree hn he s), hg]
    rfl
  have hCount (α : I) : ((S α).card : ℝ) * T α = J α := by
    change ((S α).card : ℝ) * (J α / ((S α).card : ℝ)) = J α
    by_cases h0 : (S α).card = 0
    · have hS : (S α) = ∅ := Finset.card_eq_zero.mp h0
      have hJ : J α = 0 := by
        have H := manuscript_taylor_hom_coeff_eq_slot_sum (p n) hn α
        change J α = ∑ w ∈ S α, ((p n) fun j =>
          EuclideanSpace.basisFun (Fin d) ℝ (w j)).re at H
        rw [hS,Finset.sum_empty] at H
        exact H
      rw [hJ,zero_div,mul_zero]
    · rw [mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
  have hFiber :
      (∑ s : W, T (L s) * Y (L s)) =
        ∑ α : I, J α * Y α := by
    calc
      _ = ∑ α : I, ∑ _w ∈ S α, T α * Y α :=
        (Finset.sum_fiberwise' Finset.univ L (fun α => T α * Y α)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro α _
        rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,hCount]
  calc
    _ = ∑ s : W, manuscriptActualTaylorEvenMomentTarget p (G s) *
        (∏ j : Fin n, e.ofLp (s j)) :=
      manuscript_actual_even_word_directional_moment_integral e G hLabel V hV hVC _ hm
    _ = c * (∑ s : W, T (L s) * Y (L s)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => by rw [hTarget,hWord,mul_assoc])
    _ = _ := by
      rw [hFiber]
      exact congrArg (fun a : ℝ => c * a)
        (manuscript_taylor_hom_monomial_recovery (p n) hn e).symm

end TuranConvex
