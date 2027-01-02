module
public import Erdos1189.CutoffPolynomialCore
public import Erdos1189.IntegerPolynomial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem cutoffPolynomial_at_max (k : ℕ) (hk : 5≤k) :
    enumeratedI k=cutoffPolynomial (enumeratedM k) k := by
  rw [cutoffPolynomial_apply,cutoffRoster_size,enumeratedI]
  congr 1
  symm
  apply Finset.filter_eq_self.mpr
  intro S hS
  obtain ⟨hI,hc⟩:=(irreducibleRoster_spec k S).mp hS
  exact (enumeratedM_spec k hk).2 S hI hc

theorem cutoffPolynomial_zero_iff_below (k x : ℕ) (hk : 5≤k) :
    cutoffPolynomial x k=0 ↔ x<enumeratedm k := by
  rw [cutoffPolynomial_apply,cutoffRoster_size,Finset.card_eq_zero]
  constructor
  · intro h
    by_contra hnot
    obtain ⟨S,hI,hc,he⟩:=(enumeratedm_spec k hk).1
    have hm : modulusMaximum S≤x := by omega
    have hmem : S∈(irreducibleRoster k).filter (fun S=>modulusMaximum S≤x) := Finset.mem_filter.mpr
      ⟨(irreducibleRoster_spec k S).mpr ⟨hI,hc⟩,hm⟩
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hs,hm⟩:=Finset.mem_filter.mp hS
    obtain ⟨hI,hc⟩:=(irreducibleRoster_spec k S).mp hs
    have hle := (enumeratedm_spec k hk).2 S hI hc
    omega

theorem cutoffPolynomial_missing_count (k : ℕ) (hk : 5≤k) :
    ((Finset.range (enumeratedM k)).filter fun x=>cutoffPolynomial x k=0).card=enumeratedm k := by
  have hle : enumeratedm k≤enumeratedM k := by
    obtain ⟨S,hI,hc,he⟩:=(enumeratedm_spec k hk).1
    rw [←he]
    exact (enumeratedM_spec k hk).2 S hI hc
  have he : (Finset.range (enumeratedM k)).filter (fun x=>cutoffPolynomial x k=0)=
      Finset.range (enumeratedm k) := by
    ext x
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,cutoffPolynomial_zero_iff_below k x hk]
    omega
  rw [he,Finset.card_range]

end Erdos1189
