module
public import TuranConvex.CompareShapeVariationTangentWedgeEuclideanNormSq
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology

namespace TuranConvex

/-- Take one finite maximum of all real plane cutoffs, then apply the
checked tangent Euclidean norm recovery, uniformly on the original sphere. -/
theorem compareShapeVariation_tangentWedge_uniformNorm
    (d : ℕ) (T : Type*) (x : T → EuclideanSpace ℝ (Fin d))
    (g : ℕ → T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ y, ‖x y‖ = 1) (ht : ∀ n y, inner ℝ (x y) (g n y) = 0)
    (hp : ∀ (i j : Fin d) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ y,
        |x y j * g n y i - x y i * g n y j| ≤ ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖g n y‖ < ε := by
  intro ε hε
  let C : ℝ := (d : ℝ) ^ 3
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := pow_nonneg (Nat.cast_nonneg d) _
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hδ : 0 < δ := div_pos hε hC1
  have hboth : ∀ᶠ n in atTop, ∀ i j : Fin d, ∀ y,
      |x y j * g n y i - x y i * g n y j| ≤ δ :=
    Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (fun j =>
      Filter.eventually_atTop.2 (hp i j δ hδ)))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hboth
  refine ⟨N, fun n hn y => ?_⟩
  have hnorm := compareShapeVariation_tangentWedge_euclideanNormSq d
    (x y) (g n y) δ (hx y) (ht n y) (fun i j => hN n hn i j y)
  have hScale : (d : ℝ) * ((d : ℝ) * δ) ^ 2 = C * δ ^ 2 := by
    dsimp only [C]
    ring
  rw [hScale] at hnorm
  have hCbest : C < (C + 1) ^ 2 := by nlinarith only [sq_nonneg C,hC]
  have hδsq : 0 < δ ^ 2 := pow_pos hδ 2
  have hProd : C * δ ^ 2 < (C + 1) ^ 2 * δ ^ 2 :=
    mul_lt_mul_of_pos_right hCbest hδsq
  have hδeq : δ * (C + 1) = ε := (div_mul_cancel₀ ε hC1.ne')
  have hExact : (C + 1) ^ 2 * δ ^ 2 = ε ^ 2 := by
    calc
      _ = (δ * (C + 1)) ^ 2 := by ring
      _ = _ := by rw [hδeq]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hnorm.trans_lt (hProd.trans_eq hExact))

end TuranConvex
