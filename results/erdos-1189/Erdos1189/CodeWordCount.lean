module
public import Erdos1189.CodeBijection
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- The surviving symbols of a unary code position are the exact
complement of the symbols prescribed by its retained rows. -/
def unaryCodeSurvivors {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (U:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v)) (v:Fin h) :
    Finset (Fin (m v)) :=
  Finset.univ \ ((R∩U v).image (fun r=>a r v))

theorem unaryCodeSurvivors_card_ge {ρ:Type*} [DecidableEq ρ] {h:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (U:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (l:ℕ) (v:Fin h)
    (hl:l≤m v) (hc:(U v).card≤m v-l) :
    l≤(unaryCodeSurvivors R U a v).card := by
  have he:((R∩U v).image (fun r=>a r v)).card≤(U v).card :=
    Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_right)
  have ht:(unaryCodeSurvivors R U a v).card+
      ((R∩U v).image (fun r=>a r v)).card=m v := by
    unfold unaryCodeSurvivors
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  omega

/-- A codeword is a choice from every genuine surviving unary alphabet. -/
abbrev SurvivingCodeword {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (U:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v)) :=
  ∀ v:Fin h,↥(unaryCodeSurvivors R U a v)

theorem survivingCodeword_card_ge {ρ:Type*} [DecidableEq ρ] {h:ℕ}
    {m:Fin h→ℕ} (R:Finset ρ) (U:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (l:ℕ)
    (hl:∀ v,l≤m v) (hc:∀ v,(U v).card≤m v-l) :
    l^h≤Fintype.card (SurvivingCodeword R U a) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  calc
    l^h = ∏ _v:Fin h,l := by simp
    _≤∏ v,(unaryCodeSurvivors R U a v).card :=
      Finset.prod_le_prod (fun v _=>unaryCodeSurvivors_card_ge R U a l v (hl v) (hc v))

/-- Full bin alternative on the actual surviving codeword product and
arbitrary retained row identities. Here Q is the actual prime roster;
the paper's n_a = l_a^h is the exact cardinality premise. -/
theorem survivingCodeword_bijection {ρ Q:Type*} [DecidableEq ρ] [Fintype Q]
    {h:ℕ} {m:Fin h→ℕ} (R:Finset ρ) (U:Fin h→Finset ρ)
    (a:ρ→∀ v,Fin (m v)) (P:Q→ℕ) (B:Q→Fin h→Finset ρ)
    (b:∀ q:Q,ρ→Fin (P q)) (c:Q→Fin h→ℕ) (l:ℕ)
    (hl:∀ v,l≤m v) (hc:∀ v,(U v).card≤m v-l)
    (hQ:Fintype.card Q=l^h)
    (hcap:∀ q v,(B q v).card≤c q v)
    (htotal:∀ q,(∑ v,c q v)≤P q)
    (hbig:∀ q v,2*P q<4*h*c q v) :
    let r:=fun (w:SurvivingCodeword R U a) (q:Q)=>
      codeRestricted R (B q) a (b q) (fun v=>(w v).val)
    (∃ w,∀ q,¬r w q) ∨ ∃ e:SurvivingCodeword R U a≃Q,∀ w q,r w q↔e w=q := by
  dsimp only
  apply restriction_bijection_or_empty _
  · rw [hQ]
    exact survivingCodeword_card_ge R U a l hl hc
  · intro w w' q hw hw'
    have he:=codeRestricted_unique R (B q) a (b q)
      (fun v=>(w v).val) (fun v=>(w' v).val) (c q) (hcap q) (htotal q) (hbig q) hw hw'
    funext v
    exact Subtype.ext (congrFun he v)

end Erdos1189
