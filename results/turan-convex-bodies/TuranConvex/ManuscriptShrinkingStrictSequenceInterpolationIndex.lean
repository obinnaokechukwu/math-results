module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TuranConvex

/-- A decreasing positive sequence tending to zero admits a genuine
interpolation index: it picks the original n at its own positive
parameter and tends to infinity on both sides of zero. This supports
an actual two-sided support-path extension, once the uniform C²
support activation is available. No geometric extension is claimed. -/
public theorem manuscript_shrinking_strict_sequence_interpolation_index
    (s : ℕ → ℝ) (hpos : ∀ n, 0 < s n) (hanti : StrictAnti s)
    (hsmall : ∀ n, s n < 1/((n:ℝ)+1)) :
    ∃ j : ℝ → ℕ, (∀ n, j (s n) = n) ∧
      ∀ N : ℕ, ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ → N ≤ j t := by
  classical
  let A (t : ℝ) : Set ℕ := {n | |t| ≤ s n}
  let j (t : ℝ) := sSup (A t)
  have hBdd (t : ℝ) (ht : t ≠ 0) : BddAbove (A t) := by
    have htpos := abs_pos.mpr ht
    obtain ⟨N,hN⟩ := exists_nat_gt (|t|⁻¹)
    refine ⟨N,?_⟩
    intro n hn
    change |t| ≤ s n at hn
    have hlt : |t| < 1/((n:ℝ)+1) := hn.trans_lt (hsmall n)
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hm := (lt_div_iff₀ hp).mp hlt
    have hn' : (n:ℝ)+1 < |t|⁻¹ := by
      rw [inv_eq_one_div]
      exact (lt_div_iff₀ htpos).2 (by simpa only [mul_comm] using hm)
    have hcast : (n:ℝ) ≤ (N:ℝ) := by linarith
    exact_mod_cast hcast
  refine ⟨j,?_,?_⟩
  · intro n
    have hsn : s n ≠ 0 := (hpos n).ne'
    have hn : n ∈ A (s n) := by
      change |s n| ≤ s n
      rw [abs_of_pos (hpos n)]
    have hlow : n ≤ j (s n) := le_csSup (hBdd (s n) hsn) hn
    have hupper : j (s n) ≤ n := by
      apply csSup_le ⟨n,hn⟩
      intro m hm
      change |s n| ≤ s m at hm
      rw [abs_of_pos (hpos n)] at hm
      exact le_of_not_gt (fun hnm => (not_lt_of_ge hm) (hanti hnm))
    exact le_antisymm hupper hlow
  · intro N
    refine ⟨s N,hpos N,?_⟩
    intro t ht hclose
    have hm : N ∈ A t := hclose.le
    exact le_csSup (hBdd t ht) hm

end TuranConvex
