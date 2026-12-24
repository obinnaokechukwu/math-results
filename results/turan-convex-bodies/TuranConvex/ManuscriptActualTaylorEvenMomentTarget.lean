module
public import TuranConvex.ManuscriptEvenMonomialNonzeroOnInnerBall
public import TuranConvex.ManuscriptTaylorMonomialRecovery
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic

open scoped BigOperators

namespace TuranConvex

private theorem manuscriptTaylor_slot_degree {d n N : ℕ}
    (hn : n ≤ N) (s : Fin n → Fin d) :
    manuscriptTaylorDegree (manuscriptTaylorSlotIndex hn s) = n := by
  have H := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin d)) s
  simpa only [manuscriptTaylorDegree,manuscript_taylor_slot_index_val,Finset.mem_univ,
    Finset.filter_true,Finset.card_univ,Fintype.card_fin] using H
public def manuscriptActualTaylorEvenSlot {d n N : ℕ}
    (hn : n ≤ N) (he : n % 2 = 0) (s : Fin n → Fin d) :
    ManuscriptEvenMultiIndex d N :=
  ⟨manuscriptTaylorSlotIndex hn s, by
    change manuscriptTaylorDegree (manuscriptTaylorSlotIndex hn s) ≤ N ∧
      manuscriptTaylorDegree (manuscriptTaylorSlotIndex hn s) % 2 = 0
    rw [manuscriptTaylor_slot_degree]
    exact ⟨hn,he⟩⟩

public theorem manuscript_actual_Taylor_even_slot_val {d n N : ℕ}
    (hn : n ≤ N) (he : n % 2 = 0) (s : Fin n → Fin d) :
    (manuscriptActualTaylorEvenSlot hn he s).val = manuscriptTaylorSlotIndex hn s := by
  rfl

public theorem manuscript_actual_Taylor_even_slot_degree {d n N : ℕ}
    (hn : n ≤ N) (he : n % 2 = 0) (s : Fin n → Fin d) :
    manuscriptTaylorDegree (manuscriptActualTaylorEvenSlot hn he s).val = n := by
  rw [manuscript_actual_Taylor_even_slot_val,manuscriptTaylor_slot_degree]

@[expose] public noncomputable def manuscriptActualTaylorMomentValue {d n N : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox d N) : ℝ := by
  classical
  exact (-1 : ℝ)^(n / 2) * (n.factorial : ℝ) *
    (manuscriptTaylorHomCoeff (p n) hn α /
      (((Finset.univ : Finset (Fin n → Fin d)).filter
          (fun s => manuscriptTaylorSlotIndex hn s = α)).card : ℝ))

@[expose] public noncomputable def manuscriptActualTaylorEvenMomentTarget {d N : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
    (α : ManuscriptEvenMultiIndex d N) : ℝ :=
  manuscriptActualTaylorMomentValue p
    (show manuscriptTaylorDegree α.val ≤ N from α.property.1) α.val

public theorem manuscript_actual_Taylor_even_target_at_degree {d N n : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
    (α : ManuscriptEvenMultiIndex d N) (hn : n ≤ N)
    (hDeg : manuscriptTaylorDegree α.val = n) :
    manuscriptActualTaylorEvenMomentTarget p α =
      manuscriptActualTaylorMomentValue p hn α.val := by
  subst n
  rfl

end TuranConvex
