module
public import Erdos1189.ActualPairLabel

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- The designated real pair candidate contains the chosen earlier
prime, because its type is exactly {j,i} and its small tuple is empty. -/
theorem pairCandidate_earlier_mem {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j i:Fin b) (hj:j< i)
    (hprod:u (large j)*u (large i)≤x)
    (hw:0<w (constructionPairType large u x j i hj hprod))
    (choice:∀ a,Option (Q a)) (dummy:∀ a,Q a) (q:Q (large j))
    (hq:choice (large j)=some q) :
    (⟨large j,q⟩:ConstructionPrime I Q)∈
      patternLargePrimeSet (testCandidateRow choice dummy (pairTestCandidate w j i hj hprod hw dummy)) := by
  let A:=constructionPairType large u x j i hj hprod
  let cand:=pairTestCandidate w j i hj hprod hw dummy
  let a:↥A.val:=⟨large j,by simp [A,constructionPairType]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,?_⟩,⟨j,rfl⟩⟩
  change Sigma.mk (large j) (if ha:large j∈smallTypeBins A then cand.2 ⟨large j,ha⟩
    else (choice (large j)).getD (dummy (large j)))=Sigma.mk (large j) q
  have hn:large j∉smallTypeBins A:=by
    rw [constructionPairType_no_small]
    simp
  rw [dite_eq_right hn,hq]
  rfl

end Erdos1189
