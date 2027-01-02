module
public import Erdos1189.IntegerPolynomialCore
public import Erdos1189.MaximumModulus
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem irreducibleRoster_nonempty (k : ℕ) (hk : 5≤k) : (irreducibleRoster k).Nonempty := by
  obtain ⟨S,hI,hc,_⟩:=max_exists k hk
  exact ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hc⟩⟩

theorem enumeratedm_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedm k) ∧
    ∀ S, Irreducible S → S.card=k → enumeratedm k≤modulusMaximum S := by
  have h := (irreducibleRoster_nonempty k hk).image modulusMaximum
  obtain ⟨S,hS,he⟩:=Finset.mem_image.mp (minOrZero_mem _ h)
  exact ⟨⟨S,(irreducibleRoster_spec k S).mp hS |>.1,
    (irreducibleRoster_spec k S).mp hS |>.2,he⟩,
    fun S hI hc=>minOrZero_le _ _ (Finset.mem_image.mpr
      ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hc⟩,rfl⟩)⟩

theorem enumeratedM_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedM k) ∧
    ∀ S, Irreducible S → S.card=k → modulusMaximum S≤enumeratedM k := by
  have h := (irreducibleRoster_nonempty k hk).image modulusMaximum
  obtain ⟨S,hS,he⟩:=Finset.mem_image.mp (maxOrZero_mem _ h)
  exact ⟨⟨S,(irreducibleRoster_spec k S).mp hS |>.1,
    (irreducibleRoster_spec k S).mp hS |>.2,he⟩,
    fun S hI hc=>le_maxOrZero _ _ (Finset.mem_image.mpr
      ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hc⟩,rfl⟩)⟩

theorem enumeratedR_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ reciprocalWeight S=enumeratedR k) ∧
    ∀ S, Irreducible S → S.card=k → reciprocalWeight S≤enumeratedR k := by
  have h := (irreducibleRoster_nonempty k hk).image reciprocalWeight
  obtain ⟨S,hS,he⟩:=Finset.mem_image.mp (maxOrZero_mem _ h)
  exact ⟨⟨S,(irreducibleRoster_spec k S).mp hS |>.1,
    (irreducibleRoster_spec k S).mp hS |>.2,he⟩,
    fun S hI hc=>le_maxOrZero _ _ (Finset.mem_image.mpr
      ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,hc⟩,rfl⟩)⟩

theorem enumeratedM_exact (k : ℕ) (hk : 5≤k) : enumeratedM k=3*2^(k-3) := by
  obtain ⟨⟨S,hS,hc,he⟩,hBound⟩:=enumeratedM_spec k hk
  have hS0 := coverable_nonempty hS.1
  have hu := irreducible_modulus_bound S hS _ (modulusMaximum_mem S hS0)
  rw [hc,he] at hu
  obtain ⟨T,hT,hTc,hTop⟩:=max_exists k hk
  have hT0 := coverable_nonempty hT.1
  have hle : 3*2^(k-3)≤modulusMaximum T := by
    rw [modulusMaximum,dite_eq_left hT0]
    exact Finset.le_max' _ _ hTop
  exact le_antisymm hu (hle.trans (hBound T hT hTc))

end Erdos1189
