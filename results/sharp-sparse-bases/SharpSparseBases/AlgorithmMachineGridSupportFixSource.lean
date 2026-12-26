module
public import SharpSparseBases.AlgorithmMachineGridSupportLookup
public import SharpSparseBases.AlgorithmMachineGridSupportReplace
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportLookup
open GridJobs
universe u
variable {d:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem fixedFor_other (S:GridSupports Z b) (base:SupportAssignment S) (h:FullOrSingleton S)
    (s:GridSlot b) (z:↥(S s)) (base':SupportAssignment (fixSupport S s z))
    (t:GridSlot b) (hne:t≠s):
    fixedFor (fixSupport S s z) base' t=fixedFor S base t:=by
  have he:fixSupport S s z t=S t:=by simp [fixSupport,hne]
  unfold fixedFor
  by_cases ht:S t=Finset.univ
  · simp [he,ht]
  · have ht':fixSupport S s z t≠Finset.univ:=by rw [he];exact ht
    obtain ⟨v,hv⟩:∃v,S t={v}:=(h t).resolve_left ht
    have hb:(base t).val=v:=Finset.mem_singleton.mp (hv ▸ (base t).property)
    have hb':(base' t).val=v:=by
      have H:fixSupport S s z t={v}:=he.trans hv
      exact Finset.mem_singleton.mp (H ▸ (base' t).property)
    simp only [ht,ht',ite_false,hb,hb']

theorem fixedFor_self (S:GridSupports Z b) (s:GridSlot b) (z:↥(S s))
    (base':SupportAssignment (fixSupport S s z)) (alphabet:∀i,Z i≃Fin (sizes i)):
    fixedFor (fixSupport S s z) base' s=if sizes s.1=1 then none else some z.val :=by
  have he:fixSupport S s z s={z.val}:=by simp [fixSupport]
  have hcard:Fintype.card (Z s.1)=sizes s.1:=by simpa using Fintype.card_congr (alphabet s.1)
  have hfull:fixSupport S s z s=Finset.univ ↔ sizes s.1=1:=by
    rw [he]
    constructor
    · intro hh
      have H:=congrArg Finset.card hh
      simpa [hcard] using H.symm
    · intro hh
      have h1:Fintype.card (Z s.1)=1:=hcard.trans hh
      apply Finset.eq_univ_of_card
      simp [h1]
  have hb:(base' s).val=z.val:=Finset.mem_singleton.mp (he ▸ (base' s).property)
  unfold fixedFor
  simp only [hfull,hb]

theorem supportCodes_fix (S:GridSupports Z b) (base:SupportAssignment S) (h:FullOrSingleton S)
    (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩))
    (base':SupportAssignment (fixSupport S ⟨i,j⟩ z)):
    let old:=supportCodes S alphabet base i
    let new:=if sizes i=1 then 0 else (alphabet i z.val).val+1
    supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base' i=
      old.take j.val++new::old.drop (j.val+1) :=by
  dsimp only
  let old:=supportCodes S alphabet base i
  let new:=if sizes i=1 then 0 else (alphabet i z.val).val+1
  have hl:old.length=b i:=by simp [old,supportCodes]
  have hj:j.val<old.length:=by rw [hl];exact j.isLt
  have hset:(old.set j.val new)=old.take j.val++new::old.drop (j.val+1):=by
    rw [List.set_eq_take_append_cons_drop,ite_eq_left hj]
  rw [←hset]
  apply List.ext_getElem
  · simp [supportCodes,hl]
  · intro k hk hk'
    by_cases hEq:k=j.val
    · subst k
      rw [List.getElem_set_self]
      simp only [supportCodes,List.getElem_ofFn,fixedFor_self S ⟨i,j⟩ z base' alphabet,new]
      split <;> rfl
    · rw [List.getElem_set_ne (Ne.symm hEq)]
      simp only [old,supportCodes,List.getElem_ofFn]
      rw [fixedFor_other S base h ⟨i,j⟩ z base' ⟨i,⟨k,by simpa [supportCodes] using hk⟩⟩]
      intro he;have H:=congrArg (fun t:GridSlot b=>t.2.val) he;exact hEq H

end SharpSparseBases.Algorithm.Binary.GridSupportLookup
