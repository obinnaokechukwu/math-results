module
public import Erdos1189.TestCandidateRoster

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- A test candidate's row identity is independent of the sampled
small code choices. Only the actual large choices are used to
complete its given small tuple. -/
theorem testCandidateRow_congr_large {I:Type*} [DecidableEq I] {Q:I → Type*}
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {i:Fin b}
    (choice choice':∀ j,Option (Q j)) (dummy:∀ j,Q j)
    (h:∀ j,(∃ k:Fin b,large k=j) → choice j=choice' j)
    (z:TestCandidate (Q:=Q) w i) :
    testCandidateRow choice dummy z=testCandidateRow choice' dummy z := by
  unfold testCandidateRow
  have he:(fun j:↥z.1.1.val.val=>if hj:j.val∈smallTypeBins z.1.1.val then z.2 ⟨j.val,hj⟩ else (choice j.val).getD (dummy j.val))=
      (fun j:↥z.1.1.val.val=>if hj:j.val∈smallTypeBins z.1.1.val then z.2 ⟨j.val,hj⟩ else (choice' j.val).getD (dummy j.val)) := by
    funext j
    by_cases hj:j.val∈smallTypeBins z.1.1.val
    · simp only [dite_eq_left hj]
    · simp only [dite_eq_right hj]
      have hl:∃ k:Fin b,large k=j.val:=by
        by_contra hn
        exact hj (Finset.mem_filter.mpr ⟨j.property,fun k hk=>hn ⟨k,hk⟩⟩)
      rw [h j.val hl]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext he rfl))

end Erdos1189
