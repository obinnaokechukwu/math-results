module
public import Erdos1189.ControlExclusionMembership
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Equality in the physical exclusion budget forces every retained
row identity to be present and applicable. Effective symbol exclusions
may not repeat, although the original row supports may repeat. -/
theorem exclusion_budget_saturated {R A:Type*} [DecidableEq R] [DecidableEq A]
    (B C:Finset R) (f:R → A) (hC:C⊆B) (hcard:(C.image f).card=B.card) :
    C=B ∧ Set.InjOn f B := by
  have hc:C.card=B.card:=le_antisymm (Finset.card_le_card hC)
    (hcard ▸ Finset.card_image_le)
  have he:C=B:=Finset.eq_of_subset_of_card_le hC hc.ge
  subst B
  exact ⟨rfl,Finset.injOn_of_card_image_eq hcard⟩

/-- An exact unary survivor count forces every actual unary row. -/
theorem unary_budget_saturated {R:Type*} [DecidableEq R] {P n:ℕ}
    (A B:Finset R) (a:R → Fin P) (hn:n≤P) (hB:B.card=P-n)
    (hs:(Finset.univ\((A∩B).image a)).card=n) :
    B⊆A := by
  have hsum:(Finset.univ\((A∩B).image a)).card+((A∩B).image a).card=P:=by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have he:((A∩B).image a).card=B.card:=by omega
  have h: A∩B=B:=(exclusion_budget_saturated B (A∩B) a Finset.inter_subset_right he).1
  intro r hr
  exact (Finset.mem_inter.mp (h.symm ▸ hr)).1

/-- Equality in the sum over code blocks forces every physical
copy in each block, not just the total number of effective exclusions. -/
theorem code_budget_saturated {R:Type*} [DecidableEq R] {h P d:ℕ}
    {m:Fin h → ℕ} (A:Finset R) (B:Fin h → Finset R)
    (a:R → ∀ i,Fin (m i)) (b:R → Fin P) (z:∀ i,Fin (m i))
    (hd:d≤P) (hB:(∑ v,(B v).card)=P-d)
    (hs:(codeSurvivors A B a b z).card=d) :
    (∀ v,B v⊆A) ∧
      ∀ v r,r∈B v → a r v=z v := by
  let C:=codeApplicable A B a z
  have hcap (v:Fin h):(C v).card≤(B v).card:=
    Finset.card_le_card (codeApplicable_subset A B a z v)
  have hsum:=codeSurvivors_card_add A B a b z
  have he:=codeExcluded_card_le A B a b z
  have hc:∑ v,(C v).card=∑ v,(B v).card:=by
    have hb:(∑ v,(C v).card)≤∑ v,(B v).card:=Finset.sum_le_sum (fun v _=>hcap v)
    change (codeExcluded A B a b z).card≤∑ v,(C v).card at he
    omega
  have hcard (v:Fin h):(C v).card=(B v).card := by
    apply le_antisymm (hcap v)
    by_contra h
    have hlt:(C v).card<(B v).card:=lt_of_not_ge h
    have hsumlt:(∑ j,(C j).card)<∑ j,(B j).card:=Finset.sum_lt_sum (fun j _=>hcap j) ⟨v,Finset.mem_univ _,hlt⟩
    omega
  have hEq (v:Fin h):C v=B v:=
    Finset.eq_of_subset_of_card_le (codeApplicable_subset A B a z v) (hcard v).ge
  constructor
  · intro v r hr
    have hc:r∈C v:=(hEq v).symm ▸ hr
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).1
  · intro v r hr
    have hc:r∈C v:=(hEq v).symm ▸ hr
    exact (Finset.mem_filter.mp hc).2

/-- If both real reductions P→D→spare hit their lower bounds,
every row in the second block is present and applicable, and the
original code-surviving alphabet has cardinal exactly D. -/
theorem active_budget_saturated {R:Type*} [DecidableEq R] {S T D k:ℕ}
    (A B:Finset R) (a:R → Fin S) (b:R → Fin T) (y:Fin S)
    (U:Finset (Fin T)) (hD:D≤U.card) (hk:k≤D) (hB:B.card=D-k)
    (hFinal:(U\switchExcluded A B a b y).card=k) :
    U.card=D ∧ B⊆A ∧ ∀ r∈B,a r=y := by
  let C:=switchApplicable A B a y
  let E:=switchExcluded A B a b y
  have hC:C⊆B:=fun r hr=>(Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2
  have hcap:E.card≤B.card:=Finset.card_image_le.trans (Finset.card_le_card hC)
  have hsub:=Finset.le_card_sdiff E U
  change (U\E).card=k at hFinal
  have hU:U.card=D:=by omega
  have hE:E.card=B.card:=by omega
  have he:C=B:=(exclusion_budget_saturated B C b hC hE).1
  refine ⟨hU,?_,?_⟩
  · intro r hr
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp (he.symm ▸ hr)).1).1
  · intro r hr
    have hc:r∈C:=he.symm ▸ hr
    exact (Finset.mem_filter.mp hc).2

end Erdos1189
