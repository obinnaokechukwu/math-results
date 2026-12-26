module
public import SharpSparseBases.AlgorithmMachineGridChosenSource

/-! The source contiguous label order contains every row, intermediate
axis value and last-column label exactly once. Consequently the raw
E records constructed at that order are the same original incidence
records consumed by the physical site lookup. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenSource
variable {d R N : ℕ} {Z:Fin d→Type} {z:Fin d→ℕ}
def axisTag : Recount.Label R N Z→Fin (d+2)
 | .inl _=>0
 | .inr (.inl ⟨i,_⟩)=>i.castSucc.succ
 | .inr (.inr _)=>Fin.last (d+1)
theorem axisTag_mem (rz:∀ i,Z i≃Fin (z i)) (i:Fin (d+2)) (q:Recount.Label R N Z) (h:q∈labels rz i):axisTag q=i := by
  revert h
  refine Fin.cases ?_ (fun j=>?_) i
  · intro h
    obtain ⟨x,rfl⟩:=List.mem_ofFn.mp (by simpa [labels] using h : q∈List.ofFn (fun x:Fin R=>(Sum.inl x:Recount.Label R N Z)))
    rfl
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · intro h
      obtain ⟨y,rfl⟩:=List.mem_ofFn.mp (by simpa [labels] using h : q∈List.ofFn (fun y:Fin N=>(Sum.inr (Sum.inr y):Recount.Label R N Z)))
      rfl
    · intro h
      obtain ⟨y,rfl⟩:=List.mem_ofFn.mp (by simpa [labels] using h : q∈List.ofFn (fun y:Fin (z k)=>(Sum.inr (Sum.inl ⟨k,(rz k).symm y⟩):Recount.Label R N Z)))
      rfl

theorem label_nodup (rz:∀ i,Z i≃Fin (z i)) (i:Fin (d+2)) : (labels rz (R:=R) (N:=N) i).Nodup := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [labels,List.nodup_ofFn] using (Sum.inl_injective : Function.Injective (Sum.inl : Fin R→Sum (Fin R) (Sum (Sigma Z) (Fin N))))
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · simp only [labels,Fin.cons_succ,Fin.snoc_last,List.nodup_ofFn]
      intro a b h;exact Sum.inr.inj (Sum.inr.inj h)
    · simp only [labels,Fin.cons_succ,Fin.snoc_castSucc,List.nodup_ofFn]
      intro a b h
      have hh:=Sum.inl.inj (Sum.inr.inj h)
      exact (rz k).symm.injective (eq_of_heq (Sigma.mk.inj_iff.mp hh).2)

theorem labels_complete (rz:∀ i,Z i≃Fin (z i)) (q:Recount.Label R N Z):q∈(List.ofFn (labels rz)).flatten := by
  rw [List.mem_flatten]
  refine ⟨labels rz (axisTag q),List.mem_ofFn.mpr ⟨axisTag q,rfl⟩,?_⟩
  cases q with
  | inl x=>simp [axisTag,labels]
  | inr a=>cases a with
    | inl a=>
      rcases a with ⟨i,x⟩
      simp only [axisTag,labels,Fin.cons_succ,Fin.snoc_castSucc,List.mem_ofFn,Sum.inr.injEq,Sum.inl.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and]
      exact ⟨rz i x,(rz i).symm_apply_apply x⟩
    | inr y=>simp [axisTag,labels]

theorem labels_nodup (rz:∀ i,Z i≃Fin (z i)):(List.ofFn (labels rz (R:=R) (N:=N))).flatten.Nodup := by
  rw [List.nodup_flatten]
  constructor
  · intro l hl;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl;exact label_nodup rz i
  · rw [show List.ofFn (labels rz (R:=R) (N:=N))=(List.ofFn (fun i:Fin (d+2)=>i)).map (labels rz) by simp [List.map_ofFn,Function.comp_def],List.pairwise_map]
    apply (List.nodup_ofFn.mpr Function.injective_id).imp
    intro i j hij
    rw [List.disjoint_left]
    intro q hi hj
    exact hij ((axisTag_mem rz i q hi).symm.trans (axisTag_mem rz j q hj))
end SharpSparseBases.Algorithm.Binary.GridChosenSource
