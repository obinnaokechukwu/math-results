module
public import Erdos1189.ConstructionSizeChange
public import Erdos1189.DensitySynchronized
public import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

variable {I:Type*} [Fintype I] [DecidableEq I]
  {b:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

/-- The actual original type multiplicity trace starts at the
mandatory counts, ends at every type's full multiplier count,
stays inside the original bounds, and increments exactly one
type's multiplicity by one at every step. The finite step
roster is the dependent sigma of each available increment. -/
theorem original_type_trace_exists
    (w0 W:ConstructionType large u x→ℕ) (hW:∀ A,w0 A≤W A) :
    ∃ n:ℕ,∃ w:ℕ→ConstructionType large u x→ℕ,
      w 0=w0 ∧ w n=W ∧
      (∀ i A,w0 A≤w i A ∧ w i A≤W A) ∧
      (∀ i<n,∃ A,w (i+1)=increaseType (w i) A) := by
  classical
  let v (A:ConstructionType large u x):ℕ:=W A-w0 A
  let L:List (DensityIncrement v):=(Finset.univ:Finset (DensityIncrement v)).toList
  let w (i:ℕ) (A:ConstructionType large u x):ℕ:=
    w0 A+synchronizedCount v ((L.take i).toFinset) A
  have hN:L.Nodup:=Finset.nodup_toList _
  refine ⟨L.length,w,?_ ,?_ ,?_ ,?_⟩
  · funext A
    unfold w
    simp only [List.take_zero,List.toFinset_nil,synchronizedCount_empty,add_zero]
  · have hL:L.toFinset=Finset.univ:=Finset.toList_toFinset _
    funext A
    unfold w
    rw [List.take_length,hL,synchronizedCount_full]
    have h:=hW A
    dsimp [v]
    omega
  · intro i A
    have h:=synchronizedCount_le v ((L.take i).toFinset) A
    have hh:=hW A
    dsimp [w,v] at *
    omega
  · intro i hi
    let e:DensityIncrement v:=L[i]
    have hnot:e∉(L.take i).toFinset:=by
      intro he
      obtain ⟨j,hj,heq⟩:=List.mem_take_iff_getElem.mp (List.mem_toFinset.mp he)
      have hj':j<L.length:=lt_of_lt_of_le hj (min_le_right _ _)
      have hji:j=i:= (hN.getElem_inj_iff (hi:=hj') (hj:=hi)).mp heq
      omega
    have hInsert:(L.take (i+1)).toFinset=insert e ((L.take i).toFinset):=by
      rw [List.take_succ_eq_append_getElem hi,List.toFinset_append]
      ext z
      simp [e,or_comm]
    refine ⟨e.1,?_⟩
    funext A
    rw [increaseType_value]
    unfold w
    rw [hInsert,synchronizedCount_insert v _ _ hnot]
    omega

end Erdos1189
