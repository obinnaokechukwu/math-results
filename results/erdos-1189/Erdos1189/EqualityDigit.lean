module
public import Erdos1189.LocalEquality
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- A cost-tight nonempty used digit set has an actual singleton attaining
    the bound, obtained by minimizing among its equality subsets. -/
theorem exists_equality_digit (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U ⊆ usedDigits support R)
    (he : (incidentRows support R U).card = 1 + digitCost p U) :
    ∃ i ∈ U, (incidentRows support R {i}).card = p i := by
  classical
  let E := U.powerset.filter (fun V => V.Nonempty ∧
    (incidentRows support R V).card = 1 + digitCost p V)
  have hUE : U ∈ E := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (fun _ h => h), hU, he⟩
  obtain ⟨V, hVE, hmax⟩ :=
    Finset.exists_max_image E (fun V => U.card - V.card) ⟨U, hUE⟩
  have hV := Finset.mem_filter.mp hVE
  have hVU := Finset.mem_powerset.mp hV.1
  have hmin : ∀ W : Finset ι, W ⊂ V → W.Nonempty →
      (incidentRows support R W).card ≠ 1 + digitCost p W := by
    intro W hWV hW hw
    have hWU := (Finset.ssubset_iff_subset_ne.mp hWV).1.trans hVU
    have hWE : W ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWU, hW, hw⟩
    have hle := hmax W hWE
    have hlt := Finset.card_lt_card hWV
    have hVle := Finset.card_le_card hVU
    omega
  obtain ⟨i, hi⟩ := local_equality_singleton p hp support R hI V hV.2.1
    (hVU.trans hused) hV.2.2 hmin
  have hiV : i ∈ V := by rw [hi]; simp
  refine ⟨i, hVU hiV, ?_⟩
  have hEq := hV.2.2
  rw [hi, digitCost, Finset.sum_singleton] at hEq
  have hp' := hp i
  omega

end Erdos1189
