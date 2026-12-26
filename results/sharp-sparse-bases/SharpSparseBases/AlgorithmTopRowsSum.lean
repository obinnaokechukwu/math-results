module
public import SharpSparseBases.AlgorithmTopRows
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

/-- Actual top-s selection dominates the total intersections of any other
eligible size-s row set. The proof exchanges only the symmetric difference. -/
theorem topRows_sum {R : ℕ} (score : Fin R→ℕ) (p : Fin R) (s : ℕ) (hs:s≤R-1)
    (S : Finset (Fin R)) (hS:S.card=s) (hne:∀ x∈S,x≠p) :
    ∑ x∈S,score x≤∑ x∈topRows score p s,score x := by
  classical
  let T:=topRows score p s
  have hT:T.card=s:=topRows_card _ _ _ hs
  have he : (S\T).card=(T\S).card := Finset.card_sdiff_eq_card_sdiff_iff.mpr (hS.trans hT.symm)
  let f:=Finset.equivOfCardEq he
  have hm : ∀ x : ↥(S\T),score x≤score (f x) := by
    intro x
    have hx := Finset.mem_sdiff.mp x.property
    have hy := Finset.mem_sdiff.mp (f x).property
    exact topRows_dominates score p s (f x) x hy.1 hx.2 (hne x hx.1)
  have hh : ∑ x∈S\T,score x≤∑ x∈T\S,score x := by
    rw [Finset.sum_subtype (S\T) (fun _=>Iff.rfl),Finset.sum_subtype (T\S) (fun _=>Iff.rfl)]
    exact (Finset.sum_le_sum (fun x _=>hm x)).trans_eq (Equiv.sum_comp f (fun x=>score x))
  have h1 := Finset.sum_sdiff (f:=score) (Finset.inter_subset_left : S∩T⊆S)
  have h2 := Finset.sum_sdiff (f:=score) (Finset.inter_subset_right : S∩T⊆T)
  have e1 : S\(S∩T)=S\T := by ext x; simp
  have e2 : T\(S∩T)=T\S := by ext x; simp
  rw [e1] at h1
  rw [e2] at h2
  exact h1 ▸ h2 ▸ Nat.add_le_add_right hh _

end SharpSparseBases.Algorithm
