module
public import Erdos1189.TestCandidateRoster
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Actual pair type {j,i}, j< i, whose endpoint product meets x.
The paper's arithmetic guarantees this type for every pair of
distinct large bins. -/
def constructionPairType {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (u:I → ℕ) (x:ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x) : ConstructionType large u x :=
  ⟨{large j,large i},⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩,by
    have he:large j≠large i:=fun h=>hj.ne (large.injective h)
    rw [Finset.prod_insert (Finset.notMem_singleton.mpr he),Finset.prod_singleton]
    exact hprod⟩⟩

theorem constructionPairType_last {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (u:I → ℕ) (x:ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x) :
    constructionLast (constructionPairType large u x j i hj hprod)=i := by
  let A:=constructionPairType large u x j i hj hprod
  have hi:i≤constructionLast A:=constructionLast_ge A i (by simp [A,constructionPairType])
  have hmem:large (constructionLast A)∈({large j,large i}:Finset I):=constructionLast_mem A
  rcases Finset.mem_insert.mp hmem with he|he
  · have h:=large.injective he
    omega
  · exact large.injective (Finset.mem_singleton.mp he)

theorem constructionPairType_no_small {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (u:I → ℕ) (x:ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x) :
    smallTypeBins (constructionPairType large u x j i hj hprod)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨ha,hsmall⟩:=Finset.mem_filter.mp ha
  rcases Finset.mem_insert.mp ha with h|h
  · exact hsmall j h.symm
  · exact hsmall i (Finset.mem_singleton.mp h).symm

/-- A genuine label for the earlier-later pair type exists whenever
w_A>0, and has exactly one (empty) actual small tuple. -/
noncomputable def pairTestCandidate {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x)
    (hw:0<w (constructionPairType large u x j i hj hprod))
    (dummy:∀ a,Q a) : TestCandidate (Q:=Q) w i :=
  ⟨⟨⟨constructionPairType large u x j i hj hprod,constructionPairType_last large u x j i hj hprod⟩,
      ⟨0,hw⟩⟩,fun a=>dummy a.val⟩

theorem pairTestCandidate_small_count {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,Fintype (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x)
    (hw:0<w (constructionPairType large u x j i hj hprod))
    (dummy:∀ a,Q a) :
    Fintype.card (SmallTypeTuple (Q:=Q) (pairTestCandidate w j i hj hprod hw dummy).1.1.val)=1 := by
  rw [smallTypeTuple_card]
  change ∏ a∈smallTypeBins (constructionPairType large u x j i hj hprod),Fintype.card (Q a)=1
  rw [constructionPairType_no_small,Finset.prod_empty]

end Erdos1189
