module
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

variable {I:Type*} [Fintype I] [DecidableEq I]

abbrev DensityIncrement (v:I→ℕ) := Σ i:I,Fin (v i)

noncomputable def incrementFraction (v:I→ℕ) (e:DensityIncrement v) : ℝ :=
  ((e.2.val:ℝ)+1)/(v e.1:ℝ)

noncomputable def synchronizedCount (v:I→ℕ) (P:Finset (DensityIncrement v)) (i:I) : ℕ := by
  classical
  exact ((univ:Finset (Fin (v i))).filter (fun j=>Sigma.mk i j∈P)).card

def SynchronizedPrefix (v:I→ℕ) (P:Finset (DensityIncrement v)) : Prop :=
  ∀ a∈P,∀ b:DensityIncrement v,b∉P→incrementFraction v a≤incrementFraction v b

omit [Fintype I] [DecidableEq I] in
theorem incrementFraction_bounds (v:I→ℕ) (e:DensityIncrement v) :
    0<incrementFraction v e ∧ incrementFraction v e≤1 := by
  unfold incrementFraction
  have hv:0<(v e.1:ℝ):=by exact_mod_cast (show 0<v e.1 from (Nat.zero_le _).trans_lt e.2.isLt)
  exact ⟨div_pos (by positivity) hv,(div_le_iff₀ hv).mpr (by rw [one_mul];exact_mod_cast (Nat.succ_le_of_lt e.2.isLt))⟩

omit [Fintype I] in
theorem synchronizedCount_le (v:I→ℕ) (P:Finset (DensityIncrement v)) (i:I) :
    synchronizedCount v P i≤v i := by
  unfold synchronizedCount
  exact (card_le_card (filter_subset _ _)).trans_eq (by simp)

omit [Fintype I] in
theorem synchronizedCount_empty (v:I→ℕ) (i:I) : synchronizedCount v ∅ i=0 := by
  simp [synchronizedCount]

theorem synchronizedCount_full (v:I→ℕ) (i:I) : synchronizedCount v univ i=v i := by
  simp [synchronizedCount]

omit [Fintype I] in
theorem synchronizedCount_insert (v:I→ℕ) (P:Finset (DensityIncrement v))
    (e:DensityIncrement v) (he:e∉P) (i:I) :
    synchronizedCount v (insert e P) i=synchronizedCount v P i+(if i=e.1 then 1 else 0) := by
  classical
  by_cases h:i=e.1
  · subst i
    rcases e with ⟨i,j⟩
    have he' : j∉((univ:Finset (Fin (v i))).filter (fun k=>Sigma.mk i k∈P)):=by simpa using he
    have hEq: ((univ:Finset (Fin (v i))).filter (fun k=>Sigma.mk i k∈insert ⟨i,j⟩ P))=
        insert j ((univ:Finset (Fin (v i))).filter (fun k=>Sigma.mk i k∈P)) := by
      ext k
      simp
    unfold synchronizedCount
    rw [hEq,card_insert_of_notMem he']
    simp
  · have hEq: ((univ:Finset (Fin (v i))).filter (fun k=>Sigma.mk i k∈insert e P))=
        ((univ:Finset (Fin (v i))).filter (fun k=>Sigma.mk i k∈P)) := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      exact or_iff_right (fun H=>h (congrArg Sigma.fst H))
    unfold synchronizedCount
    rw [hEq,ite_eq_right h,add_zero]

/-- Genuine crossing of the fractional prefix order even when total
physical size decreases on some increments. No monotone size premise. -/
theorem synchronized_crossing (v:I→ℕ) (size:(I→ℕ)→ℕ) (k bound:ℕ)
    (hstart:size (fun _=>0)<k) (hend:k≤size v)
    (hstep:∀ P:Finset (DensityIncrement v),∀ e:DensityIncrement v,e∉P→
      size (synchronizedCount v (insert e P))≤size (synchronizedCount v P)+bound) :
    ∃ P:Finset (DensityIncrement v),∃ e:DensityIncrement v,
      e∉P ∧ SynchronizedPrefix v P ∧ SynchronizedPrefix v (insert e P) ∧
      (∀ a∈P,incrementFraction v a≤incrementFraction v e) ∧
      (∀ a:DensityIncrement v,a∉P→incrementFraction v e≤incrementFraction v a) ∧
      size (synchronizedCount v P)<k ∧ k≤size (synchronizedCount v (insert e P)) ∧
      k-size (synchronizedCount v P)≤bound := by
  classical
  let C := (univ:Finset (DensityIncrement v)).powerset.filter
    (fun P=>SynchronizedPrefix v P ∧ k≤size (synchronizedCount v P))
  have hfull:(univ:Finset (DensityIncrement v))∈C:=by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
    · intro a _ b hb;exact False.elim (hb (mem_univ _))
    · have he:synchronizedCount v univ=v:=funext (synchronizedCount_full v)
      rw [he];exact hend
  obtain ⟨Q,hQ,hmin⟩:=exists_min_image C Finset.card ⟨_,hfull⟩
  obtain ⟨_,hSync,hCross⟩:=mem_filter.mp hQ
  have hn:Q.Nonempty:=by
    by_contra h
    have hEmpty:Q=∅:=not_nonempty_iff_eq_empty.mp h
    subst Q
    have he:synchronizedCount v ∅=(fun _=>0):=funext (synchronizedCount_empty v)
    rw [he] at hCross
    omega
  obtain ⟨e,he,hmax⟩:=exists_max_image Q (incrementFraction v) hn
  let P:=Q.erase e
  have heP:e∉P:=notMem_erase _ _
  have hInsert:insert e P=Q:=insert_erase he
  have hleft:∀ a∈P,incrementFraction v a≤incrementFraction v e:=
    fun a ha=>hmax a (mem_of_mem_erase ha)
  have hright:∀ a:DensityIncrement v,a∉P→incrementFraction v e≤incrementFraction v a:=by
    intro a ha
    by_cases h:a=e
    · rw [h]
    · exact hSync e he a (fun H=>ha (mem_erase.mpr ⟨h,H⟩))
  have hP:SynchronizedPrefix v P:=fun a ha b hb=>(hleft a ha).trans (hright b hb)
  have hBelow:size (synchronizedCount v P)<k:=by
    by_contra! h
    have hm:P∈C:=mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hP,h⟩
    have hh:=hmin P hm
    change Q.card≤(Q.erase e).card at hh
    rw [card_erase_of_mem he] at hh
    have :=card_pos.mpr hn
    omega
  have hAbove:k≤size (synchronizedCount v (insert e P)):=by rw [hInsert];exact hCross
  exact ⟨P,e,heP,hP,hInsert.symm ▸ hSync,hleft,hright,hBelow,hAbove,by have :=hstep P e heP;omega⟩

end Erdos1189
