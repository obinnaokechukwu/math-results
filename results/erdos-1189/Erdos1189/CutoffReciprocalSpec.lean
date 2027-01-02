module
public import Erdos1189.CutoffPolynomial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- A genuine nonempty cutoff roster for every bound at least 12. -/
theorem cutoffRoster_nonempty (x : ℕ) (hx : 12≤x) :
    (cutoffRoster x).Nonempty := by
  obtain ⟨S,hI,hcard,_⟩:=max_exists 5 (by decide)
  have hMax : modulusMaximum S≤12 := by
    have h := irreducible_modulus_bound S hI _ (modulusMaximum_mem S (coverable_nonempty hI.1))
    rw [hcard] at h
    exact h
  exact ⟨S,(cutoffRoster_spec x S).mpr ⟨hI,hMax.trans hx⟩⟩

/-- Exact attained fixed-cutoff reciprocal maximum and universal bound. -/
theorem enumeratedCutoffR_spec (x : ℕ) (hx : 12≤x) :
    (∃ S, Irreducible S ∧ modulusMaximum S≤x ∧ reciprocalWeight S=enumeratedCutoffR x) ∧
    ∀ S, Irreducible S → modulusMaximum S≤x → reciprocalWeight S≤enumeratedCutoffR x := by
  have h := (cutoffRoster_nonempty x hx).image reciprocalWeight
  obtain ⟨S,hS,he⟩:=Finset.mem_image.mp (maxOrZero_mem _ h)
  obtain ⟨hI,hMax⟩:=(cutoffRoster_spec x S).mp hS
  exact ⟨⟨S,hI,hMax,he⟩,
    fun S hI hMax=>le_maxOrZero _ _ (Finset.mem_image.mpr
      ⟨S,(cutoffRoster_spec x S).mpr ⟨hI,hMax⟩,rfl⟩)⟩

end Erdos1189
