module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set

namespace TuranConvex

public theorem manuscript_projected_line_zero_strict_outside
    {d : ℕ} (e : EuclideanSpace ℝ (Fin (d+1))) (h : ℝ) (hh : 0 < h)
    (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ)
    (B : ℝ × (Fin d → ℝ) → EuclideanSpace ℝ (Fin (d+1)))
    (hB : ∀ p, inner ℝ e (B p) = p.1)
    (hz : ∀ x, 2*h < |inner ℝ e x| → f x = 0)
    (s : ℝ) (hs : 2 < |s|) :
    h • (∫ y : Fin d → ℝ, f (B (h*s,y))) = 0 := by
  have H (y : Fin d → ℝ) : f (B (h*s,y)) = 0 := by
    apply hz
    rw [hB (h*s,y), abs_mul, abs_of_pos hh, mul_comm (2 : ℝ) h]
    exact mul_lt_mul_of_pos_left hs hh
  simp only [H, integral_zero, smul_zero]

public theorem manuscript_projected_line_zero_including_endpoints
    (P : ℝ → ℂ) (hP : Continuous P)
    (hz : ∀ s, 2 < |s| → P s = 0) (s : ℝ) (hs : 2 ≤ |s|) : P s = 0 := by
  have hPos : EqOn P (fun _ => 0) (Ioi (2 : ℝ)) := by
    intro x hx
    exact hz x (lt_of_lt_of_le hx (le_abs_self x))
  have hNeg : EqOn P (fun _ => 0) (Iio (-2 : ℝ)) := by
    intro x hx
    have hx' : 2 < -x := by simpa only [neg_neg] using neg_lt_neg hx
    exact hz x (lt_of_lt_of_le hx' (neg_le_abs x))
  have hp := hPos.closure hP continuous_const
  have hn := hNeg.closure hP continuous_const
  rw [closure_Ioi] at hp
  rw [closure_Iio] at hn
  by_cases hx : 0 ≤ s
  · exact hp (show 2 ≤ s from (abs_of_nonneg hx) ▸ hs)
  · have hb : 2 ≤ -s := (abs_of_neg (lt_of_not_ge hx)) ▸ hs
    exact hn (show s ≤ -2 by simpa only [neg_neg] using neg_le_neg hb)

end TuranConvex
