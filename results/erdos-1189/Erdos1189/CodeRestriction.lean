module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- For a fixed prime, a retained row identity in the v-th control block
is applicable exactly when its arbitrarily reassigned code digit agrees. -/
def codeApplicable {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (w:∀ v,Fin (m v)) (v:Fin h) : Finset ρ :=
  (R∩B v).filter (fun r=>a r v=w v)

/-- Actual excluded prime alphabet, counting repeated row identities
only once per excluded digit. No assumption of surviving prescriptions. -/
def codeExcluded {ρ:Type*} [DecidableEq ρ] {h P:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (b:ρ→Fin P) (w:∀ v,Fin (m v)) : Finset (Fin P) :=
  ((Finset.univ : Finset (Fin h)).biUnion (codeApplicable R B a w)).image b

def codeSurvivors {ρ:Type*} [DecidableEq ρ] {h P:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (b:ρ→Fin P) (w:∀ v,Fin (m v)) : Finset (Fin P) :=
  Finset.univ \ codeExcluded R B a b w

theorem codeApplicable_subset {ρ:Type*} [DecidableEq ρ] {h:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (w:∀ v,Fin (m v)) (v:Fin h) :
    codeApplicable R B a w v⊆B v := by
  intro r hr
  exact (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2

theorem codeApplicable_disjoint {ρ:Type*} [DecidableEq ρ] {h:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (w w':∀ v,Fin (m v)) (v:Fin h)
    (hne:w v≠w' v) :
    Disjoint (codeApplicable R B a w v) (codeApplicable R B a w' v) := by
  apply Finset.disjoint_left.mpr
  intro r hr hr'
  exact hne ((Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hr').2)

theorem codeExcluded_card_le {ρ:Type*} [DecidableEq ρ] {h P:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (b:ρ→Fin P) (w:∀ v,Fin (m v)) :
    (codeExcluded R B a b w).card ≤ ∑ v,(codeApplicable R B a w v).card :=
  Finset.card_image_le.trans Finset.card_biUnion_le

theorem codeSurvivors_card_add {ρ:Type*} [DecidableEq ρ] {h P:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (b:ρ→Fin P) (w:∀ v,Fin (m v)) :
    (codeSurvivors R B a b w).card+(codeExcluded R B a b w).card=P := by
  unfold codeSurvivors
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

/-- For two different surviving codewords the shared block at a
differing position can spend its physical row budget only once. -/
theorem codeExcluded_pair_bound {ρ:Type*} [DecidableEq ρ] {h P:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (b:ρ→Fin P) (w w':∀ v,Fin (m v))
    (c:Fin h→ℕ) (hcap:∀ v,(B v).card≤c v) (v:Fin h)
    (hne:w v≠w' v) :
    (codeExcluded R B a b w).card+(codeExcluded R B a b w').card+c v≤
      2*∑ u,c u := by
  let f : Fin h→ℕ:=fun u=>(codeApplicable R B a w u).card
  let g : Fin h→ℕ:=fun u=>(codeApplicable R B a w' u).card
  have hf : (codeExcluded R B a b w).card≤∑ u,f u:=codeExcluded_card_le R B a b w
  have hg : (codeExcluded R B a b w').card≤∑ u,g u:=codeExcluded_card_le R B a b w'
  have hrow (u:Fin h) : f u+g u≤2*c u := by
    have h1: f u≤c u:=(Finset.card_le_card (codeApplicable_subset R B a w u)).trans (hcap u)
    have h2: g u≤c u:=(Finset.card_le_card (codeApplicable_subset R B a w' u)).trans (hcap u)
    omega
  have hv:f v+g v≤c v:=by
    have hd:=codeApplicable_disjoint R B a w w' v hne
    have hs:codeApplicable R B a w v∪codeApplicable R B a w' v⊆B v:=
      Finset.union_subset (codeApplicable_subset R B a w v) (codeApplicable_subset R B a w' v)
    have hm: (codeApplicable R B a w v∪codeApplicable R B a w' v).card≤c v:=
      (Finset.card_le_card hs).trans (hcap v)
    rw [Finset.card_union_of_disjoint hd] at hm
    exact hm
  have hsum : (∑ u∈(Finset.univ : Finset (Fin h)).erase v,(f u+g u))≤
      ∑ u∈(Finset.univ : Finset (Fin h)).erase v,2*c u :=
    Finset.sum_le_sum (fun u _=>hrow u)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have e1:=Finset.sum_erase_add (Finset.univ : Finset (Fin h)) f (Finset.mem_univ v)
  have e2:=Finset.sum_erase_add (Finset.univ : Finset (Fin h)) g (Finset.mem_univ v)
  have e3:=Finset.sum_erase_add (Finset.univ : Finset (Fin h)) c (Finset.mem_univ v)
  omega

/-- The restriction threshold is exactly fewer than P/(4h) survivors,
written without a rounding ambiguity as a strict integer inequality. -/
def codeRestricted {ρ:Type*} [DecidableEq ρ] {h P:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (b:ρ→Fin P) (w:∀ v,Fin (m v)) : Prop :=
  4*h*(codeSurvivors R B a b w).card<P

theorem codeRestricted_unique {ρ:Type*} [DecidableEq ρ] {h P:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (B:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (b:ρ→Fin P) (w w':∀ v,Fin (m v))
    (c:Fin h→ℕ) (hcap:∀ v,(B v).card≤c v)
    (htotal: (∑ u,c u)≤P) (hbig:∀ v,2*P<4*h*c v)
    (hw:codeRestricted R B a b w) (hw':codeRestricted R B a b w') : w=w' := by
  funext v
  by_contra hne
  have he:=codeExcluded_pair_bound R B a b w w' c hcap v hne
  have h1:=codeSurvivors_card_add R B a b w
  have h2:=codeSurvivors_card_add R B a b w'
  have hs:c v≤(codeSurvivors R B a b w).card+(codeSurvivors R B a b w').card:=by omega
  have hh:=Nat.mul_le_mul_left (4*h) hs
  rw [Nat.mul_add] at hh
  have hb:=hbig v
  unfold codeRestricted at hw hw'
  omega

end Erdos1189
