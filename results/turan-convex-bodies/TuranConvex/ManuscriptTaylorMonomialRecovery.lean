module
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace TuranConvex

/-- The full coordinate box for degrees through N. The coefficient of an
index outside the chosen homogeneous degree is exactly zero. -/
public abbrev ManuscriptTaylorBox (d N : ℕ) := Fin d → Fin (N+1)

@[expose] public def manuscriptTaylorDegree {d N : ℕ} (α : ManuscriptTaylorBox d N) : ℕ :=
  ∑ i, (α i).val

@[expose] public noncomputable def manuscriptTaylorMonomial
    {d N : ℕ} (α : ManuscriptTaylorBox d N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, (x.ofLp i)^((α i).val)

private def slotCount {d n : ℕ} (s : Fin n → Fin d) (i : Fin d) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun j => s j = i).card

private theorem slotCount_le {d n : ℕ} (s : Fin n → Fin d) (i : Fin d) :
    slotCount s i ≤ n := by
  simpa only [slotCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j => s j = i)

private theorem sum_slotCount {d n : ℕ} (s : Fin n → Fin d) :
    ∑ i, slotCount s i = n := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin d)) s
  simpa only [slotCount, Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin] using h

public def manuscriptTaylorSlotIndex {d n N : ℕ} (hn : n ≤ N) (s : Fin n → Fin d) :
    ManuscriptTaylorBox d N :=
  fun i => ⟨slotCount s i, Nat.lt_succ_of_le (Nat.le_trans (slotCount_le s i) hn)⟩

public theorem manuscript_taylor_slot_index_val {d n N : ℕ}
    (hn : n ≤ N) (s : Fin n → Fin d) (i : Fin d) :
    (manuscriptTaylorSlotIndex hn s i).val =
      ((Finset.univ : Finset (Fin n)).filter (fun j => s j = i)).card := by
  simp only [manuscriptTaylorSlotIndex, slotCount]

private theorem slotIndex_degree {d n N : ℕ} (hn : n ≤ N) (s : Fin n → Fin d) :
    manuscriptTaylorDegree (manuscriptTaylorSlotIndex hn s) = n := sum_slotCount s

private theorem slotIndex_monomial {d n N : ℕ} (hn : n ≤ N) (s : Fin n → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∏ j, x.ofLp (s j)) = manuscriptTaylorMonomial (manuscriptTaylorSlotIndex hn s) x := by
  rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) s (fun i => x.ofLp i)]
  simp only [manuscriptTaylorMonomial, manuscriptTaylorSlotIndex, slotCount, Finset.prod_const]

/-- Actual real coefficient: group the coordinate basis evaluations of the
already-constructed n-multilinear Taylor coefficient by occurrence count.
There is no choice of an interpolating polynomial. -/
public noncomputable def manuscriptTaylorHomCoeff {d n N : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox d N) : ℝ := by
  classical
  exact ∑ s ∈ (Finset.univ : Finset (Fin n → Fin d)).filter (fun s => manuscriptTaylorSlotIndex hn s = α),
    (p fun j => EuclideanSpace.basisFun (Fin d) ℝ (s j)).re

public theorem manuscript_taylor_hom_coeff_eq_slot_sum {d n N : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox d N) :
    manuscriptTaylorHomCoeff p hn α =
      ∑ s ∈ (Finset.univ : Finset (Fin n → Fin d)).filter
          (fun s => manuscriptTaylorSlotIndex hn s = α),
        (p fun j => EuclideanSpace.basisFun (Fin d) ℝ (s j)).re := by
  classical
  rfl

public theorem manuscript_taylor_hom_coeff_zero_off_degree {d n N : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (α : ManuscriptTaylorBox d N) (hα : manuscriptTaylorDegree α ≠ n) :
    manuscriptTaylorHomCoeff p hn α = 0 := by
  classical
  unfold manuscriptTaylorHomCoeff
  apply Finset.sum_eq_zero
  intro s hs
  exact (hα ((Finset.mem_filter.mp hs).2 ▸ slotIndex_degree hn s)).elim

public theorem manuscript_taylor_hom_monomial_recovery {d n N : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) ℂ)
    (hn : n ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    (p (fun _ => x)).re =
      ∑ α : ManuscriptTaylorBox d N,
        manuscriptTaylorHomCoeff p hn α * manuscriptTaylorMonomial α x := by
  classical
  have hx : (∑ i : Fin d, x.ofLp i • EuclideanSpace.basisFun (Fin d) ℝ i) = x := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  have hm := p.map_sum
    (fun (_ : Fin n) (i : Fin d) => x.ofLp i • EuclideanSpace.basisFun (Fin d) ℝ i)
  have hp :
      p (fun _ => x) = ∑ s : Fin n → Fin d,
        (∏ j, x.ofLp (s j)) • p (fun j => EuclideanSpace.basisFun (Fin d) ℝ (s j)) := by
    simpa only [hx, p.map_smul_univ] using hm
  let a := fun s : Fin n → Fin d =>
    (p fun j => EuclideanSpace.basisFun (Fin d) ℝ (s j)).re
  change _ = ∑ α, manuscriptTaylorHomCoeff p hn α * manuscriptTaylorMonomial α x
  have hleft :
      (p (fun _ => x)).re = ∑ s : Fin n → Fin d,
        a s * manuscriptTaylorMonomial (manuscriptTaylorSlotIndex hn s) x := by
    change Complex.reCLM (p (fun _ => x)) = _
    rw [hp, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul, smul_eq_mul, slotIndex_monomial hn s]
    exact mul_comm _ _
  rw [hleft, ← Finset.sum_fiberwise (Finset.univ : Finset (Fin n → Fin d))
    (manuscriptTaylorSlotIndex hn) (fun s => a s * manuscriptTaylorMonomial (manuscriptTaylorSlotIndex hn s) x)]
  apply Finset.sum_congr rfl
  intro α _
  unfold manuscriptTaylorHomCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  change a s * manuscriptTaylorMonomial (manuscriptTaylorSlotIndex hn s) x = a s * manuscriptTaylorMonomial α x
  rw [(Finset.mem_filter.mp hs).2]

end TuranConvex
