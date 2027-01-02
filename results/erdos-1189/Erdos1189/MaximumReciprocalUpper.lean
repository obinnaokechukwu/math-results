module
public import Erdos1189.FixedSizeUpper
public import Erdos1189.IntegerPolynomialCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos1189

/-- The available-moduli upper estimate applies to the literal maximum
over all irreducible sets, including the empty-roster convention. -/
theorem enumeratedR_upper :
    ∃ C:ℝ,0≤C∧∀ k:ℕ,4≤k→1≤Real.log (k:ℝ)→
      (enumeratedR k:ℝ)≤(3/2-Real.log 2)*Real.log (k:ℝ)+
        C*(1+Real.log (Real.log (k:ℝ))) := by
  obtain ⟨C,hC,h⟩:=irreducible_fixedSize_reciprocal_upper
  refine ⟨C,hC,?_⟩
  intro k hk hl
  classical
  by_cases hn:((irreducibleRoster k).image reciprocalWeight).Nonempty
  · have hm:=maxOrZero_mem ((irreducibleRoster k).image reciprocalWeight) hn
    obtain ⟨S,hS,he⟩:=Finset.mem_image.mp hm
    have hs:Irreducible S∧S.card=k:=(irreducibleRoster_spec k S).mp hS
    have hu:=h S hs.1 (by rw [hs.2];exact hk) (by rw [hs.2];exact hl)
    rw [hs.2] at hu
    rw [enumeratedR,←he]
    exact hu
  · have he:=Finset.not_nonempty_iff_eq_empty.mp hn
    have hz:enumeratedR k=0:=by rw [enumeratedR,he];simp [maxOrZero]
    rw [hz]
    norm_num only [Rat.cast_zero]
    have hlog:Real.log 2≤1:=by
      have hh:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
      linarith
    have hcoeff:0≤(3/2:ℝ)-Real.log 2:=by linarith
    have hll:=Real.log_nonneg hl
    exact add_nonneg (mul_nonneg hcoeff (by linarith)) (mul_nonneg hC (by positivity))

end Erdos1189
