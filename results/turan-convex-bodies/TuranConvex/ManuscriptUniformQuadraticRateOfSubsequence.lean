module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace TuranConvex

/-- The exact sequential contradiction used for the manuscript's
uniform near-ellipsoid little-oh conclusion. A subsequence estimate
for every shrinking sequence, with actual positive radius, suffices.
This is the quantifier bridge; it does not replace the genuine
C² compactness or sequence form of the C¹ shape theorem. -/
public theorem manuscript_uniform_quadratic_rate_of_subsequence
    {T : Type*} (radius gap : T → ℝ)
    (hSeq : ∀ x : ℕ → T,
      (∀ n, 0 < radius (x n) ∧ radius (x n) < 1/((n:ℝ)+1)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
          gap (x (φ n)) ≤ ε*(radius (x (φ n)))^2) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : T, 0 < radius x → radius x < δ →
      gap x ≤ ε*(radius x)^2 := by
  classical
  intro ε hε
  by_contra h
  have hBad (n : ℕ) : ∃ x : T, 0 < radius x ∧ radius x < 1/((n:ℝ)+1) ∧
      ε*(radius x)^2 < gap x := by
    have hδ : 0 < 1/((n:ℝ)+1) := by positivity
    by_contra hbad
    apply h
    refine ⟨1/((n:ℝ)+1),hδ,?_⟩
    intro x hx hxδ
    exact le_of_not_gt (fun hgt => hbad ⟨x,hx,hxδ,hgt⟩)
  choose x hx using hBad
  obtain ⟨φ,_,hRate⟩ := hSeq x (fun n => ⟨(hx n).1,(hx n).2.1⟩)
  obtain ⟨N,hN⟩ := hRate ε hε
  exact (not_lt_of_ge (hN N le_rfl)) (hx (φ N)).2.2

end TuranConvex
