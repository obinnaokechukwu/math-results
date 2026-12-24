module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace TuranConvex

/-- Quotient of the original moment numerator by the volume ratio times
the support power: first-order composition on the actual punctured path.
No derivative is assumed for the quotient. The same statement works along
a sequence filter. -/
public theorem manuscript_normalized_moment_ratio_first_order
    (l : Filter ℝ) (hs : Tendsto (fun s : ℝ => s) l (𝓝 (0 : ℝ)))
    (hs₀ : ∀ᶠ s : ℝ in l, s ≠ 0)
    (N A H : ℝ → ℝ) (N₀ N₁ A₁ H₁ : ℝ)
    (hN : Tendsto (fun s => (N s - N₀)/s) l (𝓝 N₁))
    (hA : Tendsto (fun s => (A s - 1)/s) l (𝓝 A₁))
    (hH : Tendsto (fun s => (H s - 1)/s) l (𝓝 H₁)) :
    Tendsto (fun s => (N s/(A s*H s) - N₀)/s) l
      (𝓝 (N₁ - N₀*(A₁+H₁))) := by
  have restore (F : ℝ → ℝ) (f₁ : ℝ)
      (hF : Tendsto (fun s => (F s - 1)/s) l (𝓝 f₁)) :
      Tendsto F l (𝓝 (1 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hs.mul hF)
    have he : (fun s => 1+s*((F s-1)/s)) =ᶠ[l] F := by
      filter_upwards [hs₀] with s hₛ
      have R : s*((F s-1)/s) = F s-1 := by
        rw [mul_comm, div_mul_cancel₀ _ hₛ]
      rw [R]
      ring
    simpa only [zero_mul,add_zero] using h.congr' he
  have hA₀ := restore A A₁ hA
  have hH₀ := restore H H₁ hH
  have hD₀ : Tendsto (fun s => A s * H s) l (𝓝 (1 : ℝ)) := by
    simpa only [mul_one] using hA₀.mul hH₀
  have hD : Tendsto (fun s => (A s*H s - 1)/s) l (𝓝 (A₁+H₁)) := by
    have he : (fun s => (A s-1)/s + A s*((H s-1)/s)) =ᶠ[l]
        (fun s => (A s*H s - 1)/s) := by
      exact Filter.EventuallyEq.of_eq (funext fun s => by
        rw [← mul_div_assoc,← add_div]
        congr 1
        ring)
    simpa only [one_mul] using (hA.add (hA₀.mul hH)).congr' he
  have hNum : Tendsto (fun s => (N s-N₀)/s - N₀*((A s*H s-1)/s)) l
      (𝓝 (N₁ - N₀*(A₁+H₁))) :=
    hN.sub (Filter.Tendsto.const_mul N₀ hD)
  have hL := hNum.div hD₀ one_ne_zero
  have he : (fun s => ((N s-N₀)/s - N₀*((A s*H s-1)/s))/(A s*H s)) =ᶠ[l]
      (fun s => (N s/(A s*H s)-N₀)/s) := by
    filter_upwards [hs₀,hD₀.eventually_ne one_ne_zero] with s hs hds
    have hAs := left_ne_zero_of_mul hds
    have hHs := right_ne_zero_of_mul hds
    field_simp [hs,hAs,hHs]
    ring
  simpa only [div_one] using hL.congr' he

end TuranConvex
