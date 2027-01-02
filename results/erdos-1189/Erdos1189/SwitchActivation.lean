module
public import Erdos1189.CodeBijection
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- At an actual root value, keep exactly those switch symbols not
excluded by the retained labelled root--switch rows. -/
def switchApplicable {ρ:Type*} [DecidableEq ρ] {S:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (v:Fin S) : Finset ρ :=
  (R∩B).filter (fun r=>a r=v)

def switchExcluded {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) : Finset (Fin T) :=
  (switchApplicable R B a v).image b

def switchSurvivors {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) : Finset (Fin T) :=
  Finset.univ \ switchExcluded R B a b v

def switchActive {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) : Prop :=
  2*(switchSurvivors R B a b v).card<T

theorem switchSurvivors_card_add {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) :
    (switchSurvivors R B a b v).card+(switchExcluded R B a b v).card=T := by
  unfold switchSurvivors
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]

theorem switchSurvivors_pos {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) (hB:B.card<T) :
    0<(switchSurvivors R B a b v).card := by
  have he:(switchExcluded R B a b v).card≤B.card :=
    Finset.card_image_le.trans (Finset.card_le_card (fun r hr=>
      (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2))
  have h:=switchSurvivors_card_add R B a b v
  omega

/-- The T−1 actual row identities cannot make one switch active twice.
This uses the full two-root-value exclusion budget, not an assumed
injectivity of the unknown reassignment. -/
theorem switchActive_unique {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v v':Fin S)
    (hB:B.card<T) (hv:switchActive R B a b v) (hv':switchActive R B a b v') :
    v=v' := by
  by_contra hne
  have hd:Disjoint (switchApplicable R B a v) (switchApplicable R B a v'):=by
    apply Finset.disjoint_left.mpr
    intro r hr hr'
    exact hne ((Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hr').2)
  have hs:switchApplicable R B a v∪switchApplicable R B a v'⊆B:=by
    apply Finset.union_subset
    · intro r hr;exact (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2
    · intro r hr;exact (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2
  have hsum: (switchApplicable R B a v).card+(switchApplicable R B a v').card≤B.card:=by
    rw [←Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card hs
  have h1:(switchExcluded R B a b v).card≤(switchApplicable R B a v).card :=
    Finset.card_image_le
  have h2:(switchExcluded R B a b v').card≤(switchApplicable R B a v').card :=
    Finset.card_image_le
  have e1:=switchSurvivors_card_add R B a b v
  have e2:=switchSurvivors_card_add R B a b v'
  unfold switchActive at hv hv'
  omega

/-- Once the actual partial-escape lemma shows that each surviving
root value has at least one active switch, the same finite relation
argument forces exactly one distinct switch at every surviving root
value. The live-root property is a separate mathematical input, not a
conclusion assumed about the arbitrary reassignment. -/
theorem switchActivation_bijection {ρ I:Type*} [DecidableEq ρ] [Fintype I]
    {S:ℕ} (V:Finset (Fin S)) (R:Finset ρ) (B:I→Finset ρ)
    (T:I→ℕ) (a:ρ→Fin S) (b:∀ i:I,ρ→Fin (T i))
    (hB:∀ i,(B i).card<T i) (hcard:Fintype.card I≤V.card)
    (hlive:∀ v:V,∃ i:I,switchActive R (B i) a (b i) v.val) :
    ∃ e:↥V≃I,∀ v:V,∀ i:I,switchActive R (B i) a (b i) v.val↔e v=i := by
  have hb:=restriction_bijection_or_empty
    (fun (v:V) (i:I)=>switchActive R (B i) a (b i) v.val)
    (by simpa only [Fintype.card_coe] using hcard)
    (fun v v' i hv hv'=>Subtype.ext (switchActive_unique R (B i) a (b i) v.val v'.val (hB i) hv hv'))
  rcases hb with ⟨v,hv⟩|he
  · obtain ⟨i,hi⟩:=hlive v
    exact False.elim (hv i hi)
  · exact he

end Erdos1189
