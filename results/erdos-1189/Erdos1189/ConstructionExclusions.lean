module
public import Erdos1189.ConstructionRoster
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- The h surviving code coordinates choose an actual prime in the bin.
Their product cardinality is precisely the manuscript bin cardinal. -/
noncomputable def constructionCodeEquiv {Q:Type*} [Fintype Q]
    (h l:ℕ) (hQ:Fintype.card Q=l^h) : (Fin h → Fin l) ≃ Q :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,hQ])

/-- Actual partition of the excluded prime symbols into h disjoint
blocks, of exactly the table sizes c_v. No arbitrary partition
choice is assumed: this is the finite enumeration bijection. -/
noncomputable def constructionBlockEquiv {h P d:ℕ} (c:Fin h → ℕ)
    (hc:∑ v,c v=P-d) : (Σ v:Fin h,Fin (c v)) ≃ Fin (P-d) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma];simpa only [Fintype.card_fin] using hc)

def constructionSwitchExcluded {D W:ℕ} {b:ℕ} {i j:Fin b}
    (r:Fin (D-W-(if j<i then 1 else 0))) : ℕ :=
  if j<i then W+1+r.val else if r.val=0 then 0 else W+r.val

theorem constructionSwitchExcluded_lt {D W:ℕ} {b:ℕ} {i j:Fin b}
    (hW:W+1<D) (r:Fin (D-W-(if j<i then 1 else 0))) :
    constructionSwitchExcluded r<D := by
  unfold constructionSwitchExcluded
  have hr:=r.isLt
  by_cases h:j<i
  · simp only [h,ite_true] at hr ⊢
    omega
  · simp only [h,ite_false] at hr ⊢
    split <;> omega

/-- The switch block excludes exactly all symbols outside the test's
alphabet, conditional on the selected switch value zero. -/
theorem constructionSwitchExcluded_exists {D W z:ℕ} {b:ℕ} {i j:Fin b}
    (hW:W+1<D) (hz:z<D) (hbad:W<z ∨ (¬j<i ∧ z=0)) :
    ∃ r:Fin (D-W-(if j<i then 1 else 0)),constructionSwitchExcluded r=z := by
  by_cases h:j<i
  · have hWz:W<z:=hbad.resolve_right (fun hn=>hn.1 h)
    refine ⟨⟨z-W-1,by simp only [h,ite_true];omega⟩,?_⟩
    simp only [constructionSwitchExcluded,h,ite_true]
    omega
  · by_cases hz0:z=0
    · refine ⟨⟨0,by simp only [h,ite_false];omega⟩,?_⟩
      simp [constructionSwitchExcluded,h,hz0]
    · have hWz:W<z:=hbad.resolve_right (fun hn=>hz0 hn.2)
      refine ⟨⟨z-W,by simp only [h,ite_false];omega⟩,?_⟩
      simp only [constructionSwitchExcluded,h,ite_false]
      rw [ite_eq_right (by omega:z-W≠0)]
      omega

end Erdos1189
