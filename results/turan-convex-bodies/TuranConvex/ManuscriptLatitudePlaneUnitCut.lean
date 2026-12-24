module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Prod
import TuranConvex.ManuscriptLatitudePlaneChartBijOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace TuranConvex

/-- Exact open-ball cut of the literal latitude chart. The discarded
transverse axis has codimension at least one in the physical product;
this planar result records only the genuine positive transverse sector. -/
public theorem manuscript_latitude_plane_unit_cut :
    let U := Ioo (0:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
    let V : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.1^2+z.2^2 < 1}
    let F := fun z : ℝ × ℝ => (z.1*z.2,z.1*Real.sqrt (1-z.2^2))
    Set.BijOn F U V := by
  intro U V F
  let Ua := Ioi (0:ℝ) ×ˢ Ioo (-1:ℝ) 1
  let Va := (univ : Set ℝ) ×ˢ Ioi (0:ℝ)
  have hB : BijOn F Ua Va := manuscript_latitude_plane_chart_bijOn
  have hUM : U ⊆ Ua := by
    intro z hz
    exact ⟨hz.1.1,hz.2⟩
  have hN (z : ℝ × ℝ) (hz : z ∈ Ua) : (F z).1^2+(F z).2^2 = z.1^2 := by
    have hY : (-1:ℝ) < z.2 ∧ z.2 < 1 := hz.2
    have hp : 0 < (1-z.2)*(1+z.2) := mul_pos (sub_pos.mpr hY.2) (by linarith [hY.1])
    have hY₀ : 0 ≤ 1-z.2^2 := by nlinarith only [hp]
    change (z.1*z.2)^2+(z.1*Real.sqrt (1-z.2^2))^2 = z.1^2
    rw [mul_pow,mul_pow,Real.sq_sqrt hY₀]
    ring
  refine ⟨?_,hB.2.1.mono hUM,?_⟩
  · intro z hz
    have hza := hUM hz
    have hP : 0 < (F z).2 := (hB.1 hza).2
    have hl : z.1 < 1 := hz.1.2
    have hn : 0 ≤ z.1 := hz.1.1.le
    refine ⟨hP,?_⟩
    rw [hN z hza]
    nlinarith
  · intro z hz
    have hza : z ∈ Va := ⟨mem_univ _,hz.1⟩
    obtain ⟨w,hw,he⟩ := hB.2.2 hza
    have hw0 : 0 < w.1 := hw.1
    have hNs : w.1^2 < 1 := by
      rw [← hN w hw,he]
      exact hz.2
    have hW : w.1 < 1 := by nlinarith
    exact ⟨w,⟨⟨hw0,hW⟩,hw.2⟩,he⟩

end TuranConvex
